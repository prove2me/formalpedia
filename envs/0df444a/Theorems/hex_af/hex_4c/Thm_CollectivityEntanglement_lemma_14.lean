-- Prove2me | Theorems.hex_af.hex_4c.Thm_CollectivityEntanglement_lemma_14
-- name    : CollectivityEntanglement.lemma_14
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:27:19.285654+00:00
-- url     : https://prove2.me/theorems/af4c7686-adeb-5eec-a8d2-323c6fd3e285
-- title:
--   Lemma 14 — the bootstrap seed is inherited by the next scale
-- statement:
--   Suppose a step s → s+1 has normalized ground states with ‖|Ω^{(s)}⟩ − V†_{s+1}|Ω^{(s+1)}⟩‖ ≤ ϵ_s. Then the largest eigenvalue p_{0,j}^{(s+1)} := 1 − q_{s+1,j} at every effective site j satisfies p_{0,j}^{(s+1)} ≥ 1 − b_{s+1}q_{s,*} − ϵ_s; for every child i ∈ L_j^{(s)} and any normalized top eigenvector |0_j^{(s+1)}⟩, ⟨0_j^{(s+1)}|V_{s+1,j}Q_i^{(s)}V†_{s+1,j}|0_j^{(s+1)}⟩ ≤ (q_{s,i} + ϵ_s)/p_{0,j}^{(s+1)}. If moreover b_{s+1}q_{s,*} + ϵ_s < 1/2 then p_{0,j}^{(s+1)} > 1/2, the largest eigenvalue is nondegenerate, and every child satisfies ⟨0_j^{(s+1)}|V_{s+1,j}Q_i^{(s)}V†_{s+1,j}|0_j^{(s+1)}⟩ ≤ 2(q_{s,*} + ϵ_s).
--
--   Differences from the source:
--   - generalization: the MFRG hierarchy of Supplementary Note 4 with reference vectors the top eigenvectors of the stage ground states → any valid hierarchy given as data (exact tilings, cutoffs, unit reference vectors at every stage, coisometries V V† = 1, V†V = Π_{L_j,≤z}); lower-stage reference vectors arbitrary unit vectors; reason: the proof uses only the coisometry relations and that each reference vector is a unit vector (Eqs. (S.237), (S.332)); the paper’s construction is an instance
--   - encoding: stage lattices Λ^{(s)}, local spaces K_{s,i}, block maps V_{s+1,j}, effective terms (S.246) → Skeleton/Hierarchy data; effective terms written on the full stage-(s+1) space as V_{s+1}H́^{(s)}_{L_j}V_{s+1}† and V_{s+1}H́^{(s)}_{L_j,L_j′}V_{s+1}†; descendants D_{k←s}(v) computed from the parent maps; reason: Lean convention; the other block coisometries contribute V V† = 1, so these are the local terms ⊗ identity, same instances
--   - encoding: "the largest eigenvalue is nondegenerate" → any two normalized top eigenvectors of ρ^{(s+1)}_j are proportional; reason: same content
--   - encoding: child operator V_{s+1,j}Q_i^{(s)}V_{s+1,j}† → V_{s+1,j} times Q_i on the block configurations times V_{s+1,j}†; reason: same operator
-- source:
--   D. Kim, T. Kuwahara, Collectivity limits quantum entanglement, arXiv:2609.36113v2, Supplementary Lemma 14, p. 51 (PDF 66)

import Mathlib
import Definitions.hex_f1.hex_88.Def_CollectivityEntanglement_Hierarchy

set_option autoImplicit false

open scoped BigOperators Matrix

namespace CollectivityEntanglement

open Classical

/-- Lemma 14 (Supplementary p. 51, PDF 66). Suppose a step `s → s+1` has normalized ground states with
`‖|Ω^{(s)}⟩ − V_{s+1}†|Ω^{(s+1)}⟩‖ ≤ ϵ_s` (stage-`s` reference vectors the top local eigenvectors of
`Ω^{(s)}`). Then at every effective site `j` the largest eigenvalue `p^{(s+1)}_{0,j}` of `ρ^{(s+1)}_j`
satisfies `p^{(s+1)}_{0,j} ≥ 1 − b_{s+1}q_{s,*} − ϵ_s`; for every child `i ∈ L_j^{(s)}` and every normalized
top eigenvector `|0_j^{(s+1)}⟩`, `⟨0_j^{(s+1)}|V_{s+1,j}Q_i^{(s)}V_{s+1,j}†|0_j^{(s+1)}⟩ ≤ (q_{s,i}+ϵ_s)/p^{(s+1)}_{0,j}`.
If moreover `b_{s+1}q_{s,*} + ϵ_s < 1/2`, then `p^{(s+1)}_{0,j} > 1/2`, the largest eigenvalue is
nondegenerate, and every child satisfies `⟨0_j^{(s+1)}|V_{s+1,j}Q_i^{(s)}V_{s+1,j}†|0_j^{(s+1)}⟩ ≤ 2(q_{s,*}+ϵ_s)`. -/
theorem lemma_14 (D d : ℕ) (hd : 2 ≤ d) (bc : BC) (ℓΛ : ℕ) (hℓ : 2 ≤ ℓΛ) (H : Hierarchy D ℓΛ d) (hH : H.IsValid)
    (h : TwoLocal (microDims D ℓΛ d)) (hh : h.IsValid) (s : ℕ) (hs : s < H.skel.depth)
    (Ωs : Vec (H.dims s)) (Ωs1 : Vec (H.dims (s + 1)))
    (hΩs : IsGroundVec (H.stageH h s).ham Ωs) (hΩs1 : IsGroundVec (H.stageH h (s + 1)).ham Ωs1)
    (href : IsRefOf Ωs (H.ref s)) (ϵ : ℝ) (hϵ : vnorm (Ωs - (H.Vstep s)ᴴ *ᵥ Ωs1) ≤ ϵ) :
    let b : ℝ := ((H.skel.ell (s + 1) ^ D : ℕ) : ℝ)
    ∀ j : H.skel.Site (s + 1),
      let ρ := siteState Ωs1 j
      let child : (e : Fin (H.dims (s + 1) j) → ℂ) → (i : H.skel.Site s) →
          i ∈ H.skel.blockSet s j → ℝ := fun e i hi =>
        (expect (H.V s j * Qproj (ι := ↥(H.skel.blockSet s j)) (dims := fun i => H.dims s i)
          (fun i => H.ref s i) ⟨i, hi⟩ * (H.V s j)ᴴ) e).re
      1 - b * qStar Ωs - ϵ ≤ lamMax ρ ∧
      (∀ e, IsTopEigvec ρ e → ∀ i (hi : i ∈ H.skel.blockSet s j),
        child e i hi ≤ (qOcc Ωs i + ϵ) / lamMax ρ) ∧
      (b * qStar Ωs + ϵ < 1 / 2 →
        1 / 2 < lamMax ρ ∧
        (∀ e e', IsTopEigvec ρ e → IsTopEigvec ρ e' → ∃ c : ℂ, e' = c • e) ∧
        ∀ e, IsTopEigvec ρ e → ∀ i (hi : i ∈ H.skel.blockSet s j),
          child e i hi ≤ 2 * (qStar Ωs + ϵ)) := by sorry

end CollectivityEntanglement
