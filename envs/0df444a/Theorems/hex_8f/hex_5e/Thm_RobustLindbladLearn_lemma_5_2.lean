-- Prove2me | Theorems.hex_8f.hex_5e.Thm_RobustLindbladLearn_lemma_5_2
-- name    : RobustLindbladLearn.lemma_5_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:40:05.883181+00:00
-- url     : https://prove2.me/theorems/8f5e95ad-9685-5555-bd1e-2eb91489b0e4
-- title:
--   Lemma 5.2 — coefficient-to-diamond bound ‖L_{h,G} − L_{h′,G′}‖⋄ ≤ 2Σ|Δh| + 2Σ|ΔG| ≤ 2n‖x−x′‖_{loc,1}
-- statement:
--   Lemma 5.2 (Coefficient-to-diamond bound), arXiv:2606.23652v2, p. 35. For two k-local generators L_{h,G}, L_{h',G'} in Pauli–GKSL coefficient form (every nonzero coefficient on the k-local nonidentity indices; no positivity needed), with x = (h, G), x' = (h', G'), (49) ‖L_{h,G} − L_{h',G'}‖_⋄ ≤ 2 Σ_P |h_P − h'_P| + 2 Σ_{P,Q} |G_{P,Q} − G'_{P,Q}| ≤ 2n‖x − x'‖_{loc,1}.
--
--   Differences from the source:
--   - encoding: Pauli strings in {I,X,Y,Z}^{⊗n} on (C²)^{⊗n}, superoperators on M_{2^n} → the published labels Pauli n = Fin n → Fin 4 (0 = I, 1 = X, 2 = Y, 3 = Z) on the basis Fin n → Bool, superoperators as published Super matrices; a Pauli string on a region R is the n-qubit string supported in R; reason: same objects; every statement is invariant under this representation
--   - encoding: diamond norm ‖·‖⋄ → the published diamond (supremum of ‖(T ⊗ id)(X)‖₁/‖X‖₁ with an ancilla of the system dimension); reason: an ancilla of the system dimension attains the completely bounded trace norm; same value
--   - generalization: two k-local generators in Pauli–GKSL coefficient form → any two complex coefficient arrays supported on the k-local nonidentity indices (no positivity); reason: the proof uses only the triangle inequality; specializes to generators
-- source:
--   Möbus, Bergamaschi, Stilck França, Rouzé, Robust Structure Learning of k-local Lindbladians, arXiv:2606.23652v2, Lemma 5.2, p. 35

import Mathlib
import Definitions.hex_9b.hex_ec.Def_RobustLindbladLearn_Generator

set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder Classical

namespace RobustLindbladLearn

open LindbladTolerant.Testing

/-- Lemma 5.2 (Coefficient-to-diamond bound), arXiv:2606.23652v2, p. 35. For two `k`-local
generators `L_{h,G}`, `L_{h',G'}` in Pauli–GKSL coefficient form (every nonzero coefficient on the
`k`-local nonidentity indices; no positivity needed), with `x = (h, G)`, `x' = (h', G')`, (49)
`‖L_{h,G} − L_{h',G'}‖_⋄ ≤ 2 Σ_P |h_P − h'_P| + 2 Σ_{P,Q} |G_{P,Q} − G'_{P,Q}| ≤ 2n‖x − x'‖_{loc,1}`. -/
theorem lemma_5_2 (n k : ℕ) (x x' : CoeffArray n)
    (hx : ∀ P : Pauli n, P ≠ 0 → k < weight P → x.1 P = 0 ∧ x'.1 P = 0)
    (hG : ∀ P Q : Pauli n, P ≠ 0 → Q ≠ 0 → k < (suppPair P Q).card → x.2 P Q = 0 ∧ x'.2 P Q = 0) :
    diamond (genHG x - genHG x') ≤
        2 * ∑ P ∈ hIdx n k, ‖x.1 P - x'.1 P‖ + 2 * ∑ v ∈ GIdx n k, ‖x.2 v.1 v.2 - x'.2 v.1 v.2‖ ∧
    2 * ∑ P ∈ hIdx n k, ‖x.1 P - x'.1 P‖ + 2 * ∑ v ∈ GIdx n k, ‖x.2 v.1 v.2 - x'.2 v.1 v.2‖ ≤
        2 * n * locNorm k (x - x') := by sorry

end RobustLindbladLearn
