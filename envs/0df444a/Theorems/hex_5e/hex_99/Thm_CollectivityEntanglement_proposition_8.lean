-- Prove2me | Theorems.hex_5e.hex_99.Thm_CollectivityEntanglement_proposition_8
-- name    : CollectivityEntanglement.proposition_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:29:05.003423+00:00
-- url     : https://prove2.me/theorems/5e99a799-3c41-546b-9564-ce54f640c8dc
-- title:
--   Proposition 8 — retained-range centering inf_c‖(A − c)P^v_{k→s}‖ ≤ η_{k+1:s}(Σ‖a_i‖²)^{1/2}
-- statement:
--   Let 0 ≤ k < s, v ∈ Λ^{(s)}, I ⊆ D_{k←s}(v), A^{(k)} := Σ_{i∈I} a_i^{(k)} with Hermitian scale-k one-site a_i^{(k)}. Then inf_{c∈R}‖(A^{(k)} − c1)P^v_{k→s}‖ ≤ η_{k+1:s}(Σ_{i∈I}‖a_i^{(k)}‖^2)^{1/2}; in particular for k = 0, I = D_{0←s}(v): inf_c‖(A − c1)P^v_{0→s}‖ ≤ η_s(Σ_{i∈D_{0←s}(v)}‖a_i‖^2)^{1/2}. No bound on the site dimensions is required.
--
--   Differences from the source:
--   - generalization: the MFRG hierarchy of Supplementary Note 4 with reference vectors the top eigenvectors of the stage ground states → any valid hierarchy given as data (exact tilings, cutoffs, unit reference vectors at every stage, coisometries V V† = 1, V†V = Π_{L_j,≤z}); lower-stage reference vectors arbitrary unit vectors; reason: the proof uses only the coisometry relations and that each reference vector is a unit vector (Eqs. (S.237), (S.332)); the paper’s construction is an instance
--   - encoding: stage lattices Λ^{(s)}, local spaces K_{s,i}, block maps V_{s+1,j}, effective terms (S.246) → Skeleton/Hierarchy data; effective terms written on the full stage-(s+1) space as V_{s+1}H́^{(s)}_{L_j}V_{s+1}† and V_{s+1}H́^{(s)}_{L_j,L_j′}V_{s+1}†; descendants D_{k←s}(v) computed from the parent maps; reason: Lean convention; the other block coisometries contribute V V† = 1, so these are the local terms ⊗ identity, same instances
--   - encoding: inf_{c∈ℝ}‖(A^{(k)} − c1)P^v_{k→s}‖ with the block projection P^v_{k→s} → ∃ c ∈ ℝ with ‖(A^{(k)} − c1)P_{k→s}‖ ≤ … for the global P_{k→s} = ⊗_w P^w_{k→s}; reason: the infimum of a continuous coercive function of c is attained; A^{(k)} acts on the block of v and every other factor P^w_{k→s} is a nonzero projection (it contains the reference product state), so the two norms coincide
-- source:
--   D. Kim, T. Kuwahara, Collectivity limits quantum entanglement, arXiv:2609.36113v2, Supplementary Proposition 8, p. 36 (PDF 51)

import Mathlib
import Definitions.hex_f1.hex_88.Def_CollectivityEntanglement_Hierarchy

set_option autoImplicit false

open scoped BigOperators Matrix

namespace CollectivityEntanglement

open Classical

/-- Proposition 8 (Supplementary p. 36, PDF 51). Let `0 ≤ k < s`, `v ∈ Λ^{(s)}`, `I ⊆ D_{k←s}(v)` and
`A^{(k)} := Σ_{i∈I} a_i^{(k)}` with Hermitian scale-`k` one-site operators `a_i^{(k)}`. Then
`inf_{c∈ℝ} ‖(A^{(k)} − c1)P^v_{k→s}‖ ≤ η_{k+1:s}(Σ_{i∈I}‖a_i^{(k)}‖²)^{1/2}` (in particular, for `k = 0`,
`I = D_{0←s}(v)`, the factor is `η_s`). No bound on the site dimensions is required. -/
theorem proposition_8 (D ℓΛ d : ℕ) (hd : 2 ≤ d) (H : Hierarchy D ℓΛ d) (hH : H.IsValid)
    (k s : ℕ) (hks : k < s) (hs : s ≤ H.skel.depth) (v : H.skel.Site s)
    (I : Finset (H.skel.Site k)) (hI : I ⊆ H.skel.desc k s v)
    (a : (i : H.skel.Site k) → Matrix (Fin (H.dims k i)) (Fin (H.dims k i)) ℂ)
    (ha : ∀ i, (a i).IsHermitian) :
    ∃ c : ℝ, opNorm ((∑ i ∈ I, siteOp i (a i) - (c : ℂ) • (1 : Op (H.dims k))) * H.Pto k s) ≤
      H.skel.eta k s * Real.sqrt (∑ i ∈ I, opNorm (siteOp (dims := H.dims k) i (a i)) ^ 2) := by sorry

end CollectivityEntanglement
