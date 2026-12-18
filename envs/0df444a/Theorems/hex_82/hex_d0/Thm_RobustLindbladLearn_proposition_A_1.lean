-- Prove2me | Theorems.hex_82.hex_d0.Thm_RobustLindbladLearn_proposition_A_1
-- name    : RobustLindbladLearn.proposition_A_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T13:26:33.159205+00:00
-- url     : https://prove2.me/theorems/82d0b1d8-fe2f-59fa-9d4b-a5c3b46eab92
-- title:
--   Proposition A.1 — rank-only completion can be ill-conditioned: ‖C_full^{−1}‖_{∞→∞} ≥ c λ⋆^m for a 4-local diagonal dissipator on 2m qubits
-- statement:
--   Proposition A.1 (Rank-only completion can be ill-conditioned), arXiv:2606.23652v2, p. 58. There is a universal c > 0 such that for every m ≥ 1, on 2m qubits, the diagonal Pauli dissipator L(ρ) = Σ_j (P_j ρ P_j − ρ), P_j = Z_{p_j}Z_{s_j}Z_{s_{j−1}}Z_{s_{j−3}}, is 4-local (a local-positive 4-local decomposition into the terms P_j ρ P_j − ρ on supp P_j), has support-intersection degree at most six and weighted interaction strength at most six, and its candidate dissipative patches supp P_j ∪ supp P_ℓ have size at most eight; the m probes O_i = Q_i = X_{s_i} are admissible (supported in the patch supp P_i) and their design rows a ↦ 2^{−2m} Tr[O_i L_a†(Q_i)] on the Hermitian dissipative coefficient matrix of Ŝ_D = {P_1, …, P_m} are linearly independent; and every square invertible design matrix C_full (in the real coordinates of the Hermitian coefficient matrix) whose rows include these m rows satisfies ‖C_full^{−1}‖_{∞→∞} ≥ c λ⋆^m, λ⋆ ≈ 1.46557 the largest real root of λ³ = λ² + 1.
--
--   Differences from the source:
--   - encoding: Pauli strings in {I,X,Y,Z}^{⊗n} on (C²)^{⊗n}, superoperators on M_{2^n} → the published labels Pauli n = Fin n → Fin 4 (0 = I, 1 = X, 2 = Y, 3 = Z) on the basis Fin n → Bool, superoperators as published Super matrices; a Pauli string on a region R is the n-qubit string supported in R; reason: same objects; every statement is invariant under this representation
--   - reading: the probe/row-pool vocabulary of [25] ("admissible patchwise Pauli probes", "full patchwise row pool", design matrix) → design rows a ↦ 2^{−2m}Tr[O L_a†(Q)] in the real coordinates (diagonal, real and imaginary parts above the diagonal) of the Hermitian coefficient matrix on Ŝ_D; admissible = supported in the patch supp P_i; reason: pinned reading of [25]'s notions (brief)
--   - generalization: every square full-rank completion of the probes from the full patchwise row pool → every square invertible real matrix whose rows include the m probe rows (at any positions); reason: the proof's block-triangular argument uses no property of the appended rows; specializes to completions from the pool
--   - encoding: shared qubits s_1..s_m and markers p_1..p_m on 2m qubits → sites 0..m−1 and m..2m−1 of Fin (2m); reason: relabelling
--   - encoding: support-intersection degree ≤ 6; weighted interaction strength ≤ 6 → InterDegLE of the hypergraph {supp P_j} ≤ 6; alphaD 4 of the decomposition into the terms P_jρP_j − ρ on supp P_j; reason: the decomposition of the proof (p. 59)
-- source:
--   Möbus, Bergamaschi, Stilck França, Rouzé, Robust Structure Learning of k-local Lindbladians, arXiv:2606.23652v2, Proposition A.1, p. 58

import Mathlib
import Definitions.hex_a8.hex_02.Def_RobustLindbladLearn_PropA1
import Definitions.hex_4e.hex_2c.Def_RobustLindbladLearn_Recovery

set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder Classical

namespace RobustLindbladLearn

open LindbladTolerant.Testing

/-- Proposition A.1 (Rank-only completion can be ill-conditioned), arXiv:2606.23652v2, p. 58.
There is a universal `c > 0` such that for every `m ≥ 1`, on `2m` qubits, the diagonal Pauli
dissipator `L(ρ) = Σ_j (P_j ρ P_j − ρ)`, `P_j = Z_{p_j}Z_{s_j}Z_{s_{j−1}}Z_{s_{j−3}}`, is `4`-local
(a local-positive `4`-local decomposition into the terms `P_j ρ P_j − ρ` on `supp P_j`), has
support-intersection degree at most six and weighted interaction strength at most six, and its
candidate dissipative patches `supp P_j ∪ supp P_ℓ` have size at most eight; the `m` probes
`O_i = Q_i = X_{s_i}` are admissible (supported in the patch `supp P_i`) and their design rows
`a ↦ 2^{−2m} Tr[O_i L_a†(Q_i)]` on the Hermitian dissipative coefficient matrix of
`Ŝ_D = {P_1, …, P_m}` are linearly independent; and every square invertible design matrix
`C_full` (in the real coordinates of the Hermitian coefficient matrix) whose rows include these `m`
rows satisfies `‖C_full^{−1}‖_{∞→∞} ≥ c λ⋆^m`, `λ⋆ ≈ 1.46557` the largest real root of
`λ³ = λ² + 1`. -/
theorem proposition_A_1 :
    ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, 1 ≤ m →
      (genK 4 (DA1 m) = LA1 m ∧ alphaD 4 (DA1 m) ≤ 6 ∧
        LA1 m = genHG ((fun _ => 0), fun P Q => if P = Q ∧ ∃ j : Fin m, P = PA1 j then 1 else 0) ∧
        (∀ j : Fin m, weight (PA1 j) ≤ 4) ∧
        InterDegLE ((Finset.univ : Finset (Fin m)).image (fun j => support (PA1 j))) 6 ∧
        ∀ j l : Fin m, (suppPair (PA1 j) (PA1 l)).card ≤ 8) ∧
      (∀ i : Fin m, support (probeA1 i) ⊆ support (PA1 i)) ∧
      LinearIndependent ℝ (fun i : Fin m => rowA1 (probeA1 i) (probeA1 i)) ∧
      ∀ (C : Matrix (UnkA1 m) (UnkA1 m) ℝ) (σ : Fin m → UnkA1 m), Function.Injective σ →
        (∀ i : Fin m, C (σ i) = rowA1 (probeA1 i) (probeA1 i)) → IsUnit C.det →
        c * lamStar ^ m ≤ infNormMat C⁻¹ := by sorry

end RobustLindbladLearn
