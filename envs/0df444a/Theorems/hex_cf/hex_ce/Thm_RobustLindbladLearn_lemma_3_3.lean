-- Prove2me | Theorems.hex_cf.hex_ce.Thm_RobustLindbladLearn_lemma_3_3
-- name    : RobustLindbladLearn.lemma_3_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:40:10.67851+00:00
-- url     : https://prove2.me/theorems/cfce3d4e-d398-585d-8857-893afe14017e
-- title:
--   Lemma 3.3 — local inclusion–exclusion inverse (18) of Z and ‖Z‖, ‖Z^{−1}‖ ≤ 2^k in local 1-norm
-- statement:
--   Lemma 3.3 (Local inclusion–exclusion), arXiv:2606.23652v2, p. 14. With (Zχ)_v = Σ_{A_{S̄}, |S ∪ supp A| ≤ k} χ_{P_S⊗A, Q_S⊗A} on I°_k: (18) the map (Z⁻¹y)_v = Σ_{A_{S̄} : wt(A) ≤ k − |S|} (−1)^{wt(A)} y_{(P_S⊗A, Q_S⊗A)} is the two-sided inverse of Z on arrays over I°_k; (19) ‖Z‖_{loc,1→loc,1} ≤ 2^k and ‖Z⁻¹‖_{loc,1→loc,1} ≤ 2^k.
--
--   Differences from the source:
--   - encoding: Pauli strings in {I,X,Y,Z}^{⊗n} on (C²)^{⊗n}, superoperators on M_{2^n} → the published labels Pauli n = Fin n → Fin 4 (0 = I, 1 = X, 2 = Y, 3 = Z) on the basis Fin n → Bool, superoperators as published Super matrices; a Pauli string on a region R is the n-qubit string supported in R; reason: same objects; every statement is invariant under this representation
--   - encoding: Z and Z^{−1} on arrays over I°_k, sums over extensions A_{S̄} (by k-locality only wt(A) ≤ k − |S| contribute) → Zmap/Zinv summing over extensions with |S ∪ supp A| ≤ k; (18) stated as: Zinv is a two-sided inverse of Zmap on every array over I°_k; reason: for arrays on I°_k the extensions beyond k sites are outside the index set; same map
-- source:
--   Möbus, Bergamaschi, Stilck França, Rouzé, Robust Structure Learning of k-local Lindbladians, arXiv:2606.23652v2, Lemma 3.3, p. 14

import Mathlib
import Definitions.hex_4e.hex_2c.Def_RobustLindbladLearn_Recovery

set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder Classical

namespace RobustLindbladLearn

open LindbladTolerant.Testing

/-- Lemma 3.3 (Local inclusion–exclusion), arXiv:2606.23652v2, p. 14. With
`(Zχ)_v = Σ_{A_{S̄}, |S ∪ supp A| ≤ k} χ_{P_S⊗A, Q_S⊗A}` on `I°_k`: (18) the map
`(Z⁻¹y)_v = Σ_{A_{S̄} : wt(A) ≤ k − |S|} (−1)^{wt(A)} y_{(P_S⊗A, Q_S⊗A)}` is the two-sided inverse of
`Z` on arrays over `I°_k`; (19) `‖Z‖_{loc,1→loc,1} ≤ 2^k` and `‖Z⁻¹‖_{loc,1→loc,1} ≤ 2^k`. -/
theorem lemma_3_3 (n k : ℕ) :
    (∀ (y : Arr n), ∀ v ∈ Iok n k,
      Zmap k (Zinv k y) v.1 v.2 = y v.1 v.2 ∧ Zinv k (Zmap k y) v.1 v.2 = y v.1 v.2) ∧
    ∀ z : Arr n, locNormChi k (Zmap k z) ≤ 2 ^ k * locNormChi k z ∧
      locNormChi k (Zinv k z) ≤ 2 ^ k * locNormChi k z := by sorry

end RobustLindbladLearn
