-- Prove2me | Theorems.hex_ac.hex_7d.Thm_CollectivityEntanglement_proposition_11
-- name    : CollectivityEntanglement.proposition_11
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:32:44.576356+00:00
-- url     : https://prove2.me/theorems/ac7de7b6-43d4-5f13-befb-b6ba53983e0f
-- title:
--   Proposition 11 — the dimension-free effective reflection bound δ_{s,v}(Y) ≤ A_s(v,Y)√q_{s,v}
-- statement:
--   At any defined scale s ≥ 1 with a unique gapped ground state of H^{(s)}: for every v ∈ Λ^{(s)} and Y ⊆ v^c, δ_{s,v}(Y) ≤ A_s(v,Y)√q_{s,v} with A_s(v,Y) := 8√(ḡ^{(s)}/∆^{(s)})[d^2κ_0^{seed}η_sC_0(v,Y) + Σ_{k=0}^{s−1}κ_kη_{k+1:s}C_k(v,Y)]; no factor involving d^{(s)} occurs. If D/2 < α < (D+1)/2 and z_t ≥ 1, the constants C_rob, c_rob ≥ 1 of (S.464) (depending only on D, α, d) satisfy A_s(v,Y) ≤ C_rob c_rob^s J_K Z_s [n^{(s)}]^{−β}√(ḡ^{(s)}/∆^{(s)}). If α = (D+1)/2 < D the right side acquires a factor χ_s; if (D+1)/2 < α < D the same bound holds with J_K replaced by Jµ0ℓ_{1:s}^{α−(D+1)/2}.
--
--   Differences from the source:
--   - reading: C_{D,α}: the explicit value (S.267) for D/2 < α < (D+1)/2, "a generic geometric constant" outside this interval → ∃ C depending only on D and α, equal to the explicit (S.267) value when D/2 < α < (D+1)/2; reason: p. 31 (PDF 46): "outside it, that symbol retains its generic geometric-constant meaning"
--   - generalization: the MFRG hierarchy of Supplementary Note 4 with reference vectors the top eigenvectors of the stage ground states → any valid hierarchy given as data (exact tilings, cutoffs, unit reference vectors at every stage, coisometries V V† = 1, V†V = Π_{L_j,≤z}); lower-stage reference vectors arbitrary unit vectors; reason: the proof uses only the coisometry relations and that each reference vector is a unit vector (Eqs. (S.237), (S.332)); the paper’s construction is an instance
--   - encoding: stage lattices Λ^{(s)}, local spaces K_{s,i}, block maps V_{s+1,j}, effective terms (S.246) → Skeleton/Hierarchy data; effective terms written on the full stage-(s+1) space as V_{s+1}H́^{(s)}_{L_j}V_{s+1}† and V_{s+1}H́^{(s)}_{L_j,L_j′}V_{s+1}†; descendants D_{k←s}(v) computed from the parent maps; reason: Lean convention; the other block coisometries contribute V V† = 1, so these are the local terms ⊗ identity, same instances
--   - generalization: J^{(k)}_{ij} the Kac bounds of Proposition 7 → any family with ‖h^{(k)}_{ij}‖ ≤ J^{(k)}_{ij} for the first bound; the Kac families of Proposition 7 (with c_int from the same C_{D,α}) for the bounds on A_s; reason: the first bound uses only ‖h^{(k)}_{ij}‖ ≤ J^{(k)}_{ij}; the A_s bounds are geometric estimates on the Kac families
-- source:
--   D. Kim, T. Kuwahara, Collectivity limits quantum entanglement, arXiv:2609.36113v2, Supplementary Proposition 11, p. 50 (PDF 65)

import Mathlib
import Definitions.hex_10.hex_8d.Def_CollectivityEntanglement_Transport

set_option autoImplicit false

open scoped BigOperators Matrix

namespace CollectivityEntanglement

open Classical

/-- Proposition 11 (Supplementary p. 50, PDF 65). At any defined scale `s ≥ 1` with a unique gapped
ground state of `H^{(s)}` (stage-`s` reference vectors its top local eigenvectors, stage bounds
`‖h^{(k)}_{ij}‖ ≤ J^{(k)}_{ij}`): for every `v ∈ Λ^{(s)}` and `Y ⊆ v^c`, `δ_{s,v}(Y) ≤ A_s(v,Y)√q_{s,v}` with
`A_s(v,Y) := 8(ḡ^{(s)}/∆^{(s)})^{1/2}[d²κ₀^{seed}η_sC₀(v,Y) + Σ_{k=0}^{s−1}κ_kη_{k+1:s}C_k(v,Y)]`; no factor
involving `d^{(s)}` occurs. If `D/2 < α < (D+1)/2` and `z_t ≥ 1`, the constants `C_rob, c_rob ≥ 1` of
Eq. (S.464) satisfy `A_s(v,Y) ≤ C_rob c_rob^s J_K Z_s [n^{(s)}]^{−β}(ḡ^{(s)}/∆^{(s)})^{1/2}` for the Kac
bounds `J^{(k)}_{ij}` of Proposition 7; if `α = (D+1)/2 < D` the right side acquires a factor `χ_s`; if
`(D+1)/2 < α < D` the same bound holds with `J_K` replaced by `Jµ₀ℓ_{1:s}^{α−(D+1)/2}`. Outside the
interval `C_rob`, `c_rob`, `c_int` are computed from a constant `C_{D,α}` depending only on `D, α`. -/
theorem proposition_11 (D : ℕ) (α : ℝ) (hD : 1 ≤ D) (hα0 : 0 ≤ α) (hαD : α < D) :
    (∀ (d : ℕ), 2 ≤ d → ∀ (bc : BC) (ℓΛ : ℕ) (hℓ : 2 ≤ ℓΛ) (H : Hierarchy D ℓΛ d) (hH : H.IsValid)
    (h : TwoLocal (microDims D ℓΛ d)) (hh : h.IsValid)
      (Jb : (k : ℕ) → H.skel.Site k → H.skel.Site k → ℝ)
      (hJb : ∀ k (i j : H.skel.Site k), i ≠ j → opNorm ((H.stageH h k).h2 i j) ≤ Jb k i j)
      (s : ℕ), 1 ≤ s → s ≤ H.skel.depth →
      ∀ (Jbs : H.skel.Site s → H.skel.Site s → ℝ) (gs : ℝ), (H.stageH h s).LocalBound Jbs gs →
      ∀ (Ωs : Vec (H.dims s)) (Es Δs : ℝ), 0 < Δs →
        IsGappedGroundState (H.stageH h s).ham Ωs Es Δs → IsRefOf Ωs (H.ref s) →
      ∀ (v : H.skel.Site s) (Y : Finset (H.skel.Site s)), v ∉ Y →
        H.deltaRefl s (H.stageH h s) Ωs v Y ≤ H.Arefl Jb gs Δs s v Y * Real.sqrt (qOcc Ωs v)) ∧
    ((D : ℝ) / 2 < α →
      ∃ C : ℝ, 0 ≤ C ∧ (α < (D + 1) / 2 → C = CDalpha D α) ∧
      ∀ (d : ℕ) (bc : BC) (ℓΛ : ℕ), 2 ≤ d → 2 ≤ ℓΛ → ∀ (H : Hierarchy D ℓΛ d), H.IsValid →
      ∀ (J μ0 gs Δs : ℝ), 0 ≤ J → 1 ≤ μ0 → 0 ≤ gs → 0 < Δs →
      ∀ s, 1 ≤ s → s ≤ H.skel.depth → (∀ t, 1 ≤ t → t ≤ s → 1 ≤ H.skel.z t) →
      ∀ (v : H.skel.Site s) (Y : Finset (H.skel.Site s)), v ∉ Y →
        let ci := cintOf D α C
        let Cr := CrobOf D d C
        let cr := crobOf ci
        1 ≤ Cr ∧ 1 ≤ cr ∧
        (α < (D + 1) / 2 →
          H.Arefl (fun k i j => stageKac bc α (ci ^ k * JK J μ0 * H.skel.Zs k) 1 i j) gs Δs s v Y ≤
            Cr * cr ^ s * JK J μ0 * H.skel.Zs s / (H.skel.nS s : ℝ) ^ beta D α *
              Real.sqrt (gs / Δs)) ∧
        (α = (D + 1) / 2 →
          H.Arefl (fun k i j => stageKac bc α (ci ^ k * JK J μ0 * H.skel.Zs k * H.skel.chi k) 1 i j)
              gs Δs s v Y ≤
            Cr * cr ^ s * JK J μ0 * H.skel.Zs s * H.skel.chi s / (H.skel.nS s : ℝ) ^ beta D α *
              Real.sqrt (gs / Δs)) ∧
        ((D + 1) / 2 < α →
          H.Arefl (fun k i j => stageKac bc α (ci ^ k * J * H.skel.Zs k)
              (μ0 * (H.skel.ellProd 1 k : ℝ) ^ (α - (D + 1) / 2)) i j) gs Δs s v Y ≤
            Cr * cr ^ s * (J * μ0 * (H.skel.ellProd 1 s : ℝ) ^ (α - (D + 1) / 2)) * H.skel.Zs s /
              (H.skel.nS s : ℝ) ^ beta D α * Real.sqrt (gs / Δs))) := by sorry

end CollectivityEntanglement
