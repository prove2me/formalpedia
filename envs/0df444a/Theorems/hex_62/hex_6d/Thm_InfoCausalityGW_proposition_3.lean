-- Prove2me | Theorems.hex_62.hex_6d.Thm_InfoCausalityGW_proposition_3
-- name    : InfoCausalityGW.proposition_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:39:25.67287+00:00
-- url     : https://prove2.me/theorems/626d17c5-3b8c-5d35-a54e-dbb98df61017
-- title:
--   Proposition 3 — P_λ ∉ Q_c for 0 < λ ≤ 1, and P_λ satisfies the contraction criterion for 0 ≤ λ ≤ 21 − 12√3
-- statement:
--   For every $0<\lambda\le1$, $P_\lambda$ of (54) satisfies $P_\lambda\notin Q_c(3,2)$. Furthermore, for $0\le\lambda\le21-12\sqrt3\approx0.215$ (58), it satisfies the hypotheses of Theorem 2.
--
--   Differences from the source:
--   - encoding: Q_c: tr(ρ A_{a|x} B_{b|y}) with a state ρ on one Hilbert space → a unit vector ψ in a complex Hilbert space H : Type, POVMs as positive operators summing to 1, commuting across parties; reason: a density operator is purified on H ⊗ ℓ² with the operators tensored by 1; same set
--   - encoding: marginals pA(a|x), pB(b|y) → margA / margB: averages over the other party's input of the summed table; reason: equal to the marginals for non-signalling behaviours, the only ones the statement uses
--   - encoding: D_KL(q‖p) = Σ q log(q/p) → klDiv with log₂ and the convention log(x/0) read as 0; reason: used only where supp q ⊆ supp p, where it is the divergence; homogeneous in the base
-- source:
--   arXiv:2610.06604v1, Proposition 3, p. 10

import Mathlib
import Definitions.hex_4e.hex_93.Def_InfoCausalityGW_Contraction
import Definitions.hex_e2.hex_c0.Def_InfoCausalityGW_Examples

namespace InfoCausalityGW

open scoped BigOperators
open Classical

/-- **Proposition 3** (arXiv:2610.06604v1, p. 10). For every `0 < λ ≤ 1`, `P_λ ∉ Q_c(3,2)`.
Furthermore, for `0 ≤ λ ≤ 21 − 12√3` (58), `P_λ` satisfies the hypotheses of Theorem 2. -/
theorem proposition_3 :
    (∀ lam : ℝ, 0 < lam → lam ≤ 1 → Plam lam ∉ QuantumCommuting) ∧
    (∀ lam : ℝ, 0 ≤ lam → lam ≤ 21 - 12 * Real.sqrt 3 → ContractionCriterion (Plam lam)) := by sorry

end InfoCausalityGW
