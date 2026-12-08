-- Prove2me | Theorems.hex_8d.hex_1e.Thm_CollectivityEntanglement_proposition_9
-- name    : CollectivityEntanglement.proposition_9
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:27:34.826486+00:00
-- url     : https://prove2.me/theorems/8d1eb5e7-b9e6-5f15-9773-0487ae732de0
-- title:
--   Proposition 9 — the gap controls the compressed variance
-- statement:
--   Let 0 ≤ k < s, Y_k ⊆ Λ^{(k)}, A^{(k)} = Σ_{i∈Y_k} a_i^{(k)} Hermitian one-site, A^{[k→s]} := V_{k→s}A^{(k)}V†_{k→s}. If H^{(s)} satisfies (S.257) and has a unique normalized ground state with gap ∆^{(s)}, then ∆^{(s)}Var_{Ω^{(s)}}(A^{[k→s]}) ≤ 4η_{k+1:s}^2 ḡ^{(s)} Σ_{i∈Y_k}‖a_i^{(k)}‖^2; at k = 0 the factor is η_s^2.
--
--   Differences from the source:
--   - generalization: the MFRG hierarchy of Supplementary Note 4 with reference vectors the top eigenvectors of the stage ground states → any valid hierarchy given as data (exact tilings, cutoffs, unit reference vectors at every stage, coisometries V V† = 1, V†V = Π_{L_j,≤z}); lower-stage reference vectors arbitrary unit vectors; reason: the proof uses only the coisometry relations and that each reference vector is a unit vector (Eqs. (S.237), (S.332)); the paper’s construction is an instance
--   - encoding: stage lattices Λ^{(s)}, local spaces K_{s,i}, block maps V_{s+1,j}, effective terms (S.246) → Skeleton/Hierarchy data; effective terms written on the full stage-(s+1) space as V_{s+1}H́^{(s)}_{L_j}V_{s+1}† and V_{s+1}H́^{(s)}_{L_j,L_j′}V_{s+1}†; descendants D_{k←s}(v) computed from the parent maps; reason: Lean convention; the other block coisometries contribute V V† = 1, so these are the local terms ⊗ identity, same instances
-- source:
--   D. Kim, T. Kuwahara, Collectivity limits quantum entanglement, arXiv:2609.36113v2, Supplementary Proposition 9, p. 39 (PDF 54)

import Mathlib
import Definitions.hex_f1.hex_88.Def_CollectivityEntanglement_Hierarchy

set_option autoImplicit false

open scoped BigOperators Matrix

namespace CollectivityEntanglement

open Classical

/-- Proposition 9 (Supplementary p. 39, PDF 54). Let `0 ≤ k < s`, `Y_k ⊆ Λ^{(k)}`,
`A^{(k)} = Σ_{i∈Y_k} a_i^{(k)}` with Hermitian one-site `a_i^{(k)}`, `A^{[k→s]} := V_{k→s}A^{(k)}V_{k→s}†`.
If `H^{(s)}` satisfies (S.257) with bounds `J^{(s)}_{ij}`, `ḡ^{(s)}` and has a unique normalized ground
state with gap `∆^{(s)}`, then `∆^{(s)} Var_{Ω^{(s)}}(A^{[k→s]}) ≤ 4η_{k+1:s}² ḡ^{(s)} Σ_{i∈Y_k}‖a_i^{(k)}‖²`
(at `k = 0` the factor is `η_s²`). -/
theorem proposition_9 (D d : ℕ) (hd : 2 ≤ d) (bc : BC) (ℓΛ : ℕ) (hℓ : 2 ≤ ℓΛ) (H : Hierarchy D ℓΛ d) (hH : H.IsValid)
    (h : TwoLocal (microDims D ℓΛ d)) (hh : h.IsValid) (k s : ℕ) (hks : k < s)
    (hs : s ≤ H.skel.depth) (Yk : Finset (H.skel.Site k))
    (a : (i : H.skel.Site k) → Matrix (Fin (H.dims k i)) (Fin (H.dims k i)) ℂ)
    (ha : ∀ i, (a i).IsHermitian) (Jbs : H.skel.Site s → H.skel.Site s → ℝ) (gs : ℝ)
    (hloc : (H.stageH h s).LocalBound Jbs gs) (Ωs : Vec (H.dims s)) (Es Δs : ℝ) (hΔs : 0 < Δs)
    (hgs : IsGappedGroundState (H.stageH h s).ham Ωs Es Δs) :
    Δs * variance (H.compress k s (∑ i ∈ Yk, siteOp i (a i))) Ωs ≤
      4 * H.skel.eta k s ^ 2 * gs * ∑ i ∈ Yk, opNorm (siteOp (dims := H.dims k) i (a i)) ^ 2 := by sorry

end CollectivityEntanglement
