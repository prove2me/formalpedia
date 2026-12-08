-- Prove2me | Theorems.hex_8f.hex_a8.Thm_CollectivityEntanglement_proposition_10
-- name    : CollectivityEntanglement.proposition_10
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:32:07.511471+00:00
-- url     : https://prove2.me/theorems/8fa8274f-4253-51ba-a948-8bee40d1ed5d
-- title:
--   Proposition 10 — direct-compression reflection bound δ_{s,v}(Y) ≤ 8√2d²η_s²(ḡ^{(s)}/∆^{(s)})^{1/2}C₀(v,Y)√q_{s,v}
-- statement:
--   Let v ∈ Λ^{(s)}, Y ⊆ v^c, B := D_{0←s}(v), Y0 := Y^{(0←s)}, C_0(v,Y) := (Σ_{i∈B,j∈Y0}[J^{(0)}_{ij}]^2)^{1/2}. If H^{(s)} satisfies (S.240) and has a unique normalized ground state with gap ∆^{(s)}, then δ_{s,v}(Y) ≤ 8√2 d^2 η_s^2 √(ḡ^{(s)}/∆^{(s)}) C_0(v,Y) √q_{s,v}.
--
--   Differences from the source:
--   - generalization: the MFRG hierarchy of Supplementary Note 4 with reference vectors the top eigenvectors of the stage ground states → any valid hierarchy given as data (exact tilings, cutoffs, unit reference vectors at every stage, coisometries V V† = 1, V†V = Π_{L_j,≤z}); lower-stage reference vectors arbitrary unit vectors; reason: the proof uses only the coisometry relations and that each reference vector is a unit vector (Eqs. (S.237), (S.332)); the paper’s construction is an instance
--   - encoding: stage lattices Λ^{(s)}, local spaces K_{s,i}, block maps V_{s+1,j}, effective terms (S.246) → Skeleton/Hierarchy data; effective terms written on the full stage-(s+1) space as V_{s+1}H́^{(s)}_{L_j}V_{s+1}† and V_{s+1}H́^{(s)}_{L_j,L_j′}V_{s+1}†; descendants D_{k←s}(v) computed from the parent maps; reason: Lean convention; the other block coisometries contribute V V† = 1, so these are the local terms ⊗ identity, same instances
--   - generalization: J^{(0)}_{ij} the stage-0 Kac form of Eq. (S.258) → any family with ‖h_{ij}‖ ≤ J^{(0)}_{ij}; reason: the proof uses only (S.385) ‖b_{i,j,a}‖ ≤ ‖h_{ij}‖ ≤ J^{(0)}_{ij}; the Kac form is an instance
--   - encoding: δ_{s,v}(Y) = |⟨u H u⟩ − ⟨H⟩| (S.358) → the modulus of the complex difference of the two expectation values; reason: both are real for Hermitian H_{v,Y}; same value
-- source:
--   D. Kim, T. Kuwahara, Collectivity limits quantum entanglement, arXiv:2609.36113v2, Supplementary Proposition 10, p. 42 (PDF 57)

import Mathlib
import Definitions.hex_10.hex_8d.Def_CollectivityEntanglement_Transport

set_option autoImplicit false

open scoped BigOperators Matrix

namespace CollectivityEntanglement

open Classical

/-- Proposition 10 (Supplementary p. 42, PDF 57). Let `v ∈ Λ^{(s)}`, `Y ⊆ v^c`, `B := D_{0←s}(v)`,
`Y₀ := Y^{(0←s)}` and `C₀(v,Y) := (Σ_{i∈B, j∈Y₀} [J^{(0)}_{ij}]²)^{1/2}` with stage-0 interaction bounds
`‖h_{ij}‖ ≤ J^{(0)}_{ij}`. If `H^{(s)}` satisfies (S.240), (S.257) and has a unique normalized ground
state with gap `∆^{(s)}`, with the stage-`s` reference vectors its top local eigenvectors, then
`δ_{s,v}(Y) ≤ 8√2 d² η_s² (ḡ^{(s)}/∆^{(s)})^{1/2} C₀(v,Y) √q_{s,v}`. -/
theorem proposition_10 (D d : ℕ) (hd : 2 ≤ d) (bc : BC) (ℓΛ : ℕ) (hℓ : 2 ≤ ℓΛ) (H : Hierarchy D ℓΛ d) (hH : H.IsValid)
    (h : TwoLocal (microDims D ℓΛ d)) (hh : h.IsValid)
    (Jb0 : H.skel.Site 0 → H.skel.Site 0 → ℝ) (hJb0 : ∀ i j, i ≠ j → opNorm (h.h2 i j) ≤ Jb0 i j)
    (s : ℕ) (hs1 : 1 ≤ s) (hs : s ≤ H.skel.depth) (Jbs : H.skel.Site s → H.skel.Site s → ℝ)
    (gs : ℝ) (hloc : (H.stageH h s).LocalBound Jbs gs) (Ωs : Vec (H.dims s)) (Es Δs : ℝ)
    (hΔs : 0 < Δs) (hgs : IsGappedGroundState (H.stageH h s).ham Ωs Es Δs)
    (href : IsRefOf Ωs (H.ref s)) (v : H.skel.Site s) (Y : Finset (H.skel.Site s)) (hvY : v ∉ Y) :
    H.deltaRefl s (H.stageH h s) Ωs v Y ≤
      8 * Real.sqrt 2 * (d : ℝ) ^ 2 * H.skel.eta 0 s ^ 2 * Real.sqrt (gs / Δs) *
        Real.sqrt (∑ i ∈ H.skel.desc 0 s v, ∑ j ∈ H.skel.descSet 0 s Y, Jb0 i j ^ 2) *
        Real.sqrt (qOcc Ωs v) := by sorry

end CollectivityEntanglement
