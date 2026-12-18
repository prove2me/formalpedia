-- Prove2me | Theorems.hex_cb.hex_0c.Thm_ScreeningTollsDamages_theorem_2
-- name    : ScreeningTollsDamages.theorem_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:59:04.025499+00:00
-- url     : https://prove2.me/theorems/cb0c6dc6-8bff-50d3-b711-aac23b50f25d
-- title:
--   Theorem 2 — the first-order gain inequality (4) with $\alpha,\beta,Q$ from (5) implies that damages are optimal
-- statement:
--   Suppose Assumption 1 holds, $s_A, s_B > 0$, $s_A + s_B \le 1$, $\gamma \in [0,1]$, and the market-clearing tolls satisfy $0 < c_B^* < 1$. If for some $\tilde b \in (c_B^*, 1)$ we have $\int_{c_B^*}^{\tilde b} ((1-\gamma)\tilde b - b) P_B^b\,db > (1-\gamma)(\alpha s_A + \beta s_B)$ (4), with $\alpha, \beta$ from (5), $Q = \int_{c_A^*}^{\bar a^*} (\tilde b - z_0(a))_+ f(a, z_0(a))\,da$ and $P_A^a, P_B^b, P_{AB}$ from (3), then the optimal mechanism uses damages: some feasible mechanism has a strictly larger objective (O) than every feasible mechanism that does not use damages.
--
--   Differences from the source:
--   - generalization: the optimal mechanism uses damages → some feasible mechanism has a strictly larger objective than every feasible mechanism that does not use damages; reason: this implies that every optimal mechanism (if one exists) uses damages without presupposing that an optimum exists; it is what the proof (C.4 together with Lemma 1) establishes: a damaged mechanism strictly improves on the market-clearing toll mechanism, the best undamaged one
--   - encoding: z₀ = a + c_B* − c_A*, its end point (ā*, b̄*) and z₀⁻¹ → ā* = min{1, 1 + c_A* − c_B*} and z₀⁻¹(b) = b − c_B* + c_A*; (c_A*, c_B*) given as market-clearing tolls; reason: the line z₀ through (c_A*, c_B*) leaves [0,1]² at a = min{1, 1 + c_A* − c_B*}
--   - encoding: deterministic direct mechanism (c, x, y) with the integrals (O) and (S) → measurable toll and quality rules and measurable allocation sets {y = A}, {y = B}; the toll in (O) counts for participating types only (κ(∅) = 0); reason: the integrals in (O) and (S) presuppose measurability; Appendix A (p. 35) gives the outside option toll 0; no instance changes
-- source:
--   Filip Tokarski, Screening with Tolls and Damages, arXiv:2508.04456v6, Theorem 2, pp. 15-16

import Mathlib
import Definitions.hex_62.hex_ec.Def_ScreeningTollsDamages_Mechanism
import Definitions.hex_66.hex_b2.Def_ScreeningTollsDamages_Assumption1
import Definitions.hex_f8.hex_9f.Def_ScreeningTollsDamages_tollMech

namespace ScreeningTollsDamages

open Mechanism

/-- **Theorem 2** (arXiv:2508.04456v6, Theorem 2, pp. 15-16). Suppose Assumption 1 holds and the
market-clearing toll for good `B` satisfies `0 < c_B^* < 1`. Suppose also that for some
`b̃ ∈ (c_B^*, 1)`,
`∫_{c_B^*}^{b̃} ((1 − γ) b̃ − b) P_B^b db > (1 − γ)(α s_A + β s_B)` (4),
with `α, β` from (5), `Q = ∫_{c_A^*}^{ā^*} (b̃ − z₀(a))₊ f(a, z₀(a)) da` and `P_A^a, P_B^b, P_AB`
from (3). Then the optimal mechanism uses damages.

**Formalization Note** Standing assumptions (pp. 6-7, 10): `s_A, s_B > 0`, `s_A + s_B ≤ 1`,
`γ ∈ [0, 1]`; `(c_A^*, c_B^*)` are market-clearing tolls. "The optimal mechanism uses damages":
some feasible mechanism has a strictly larger objective (O) than every feasible mechanism without
damages. -/
theorem theorem_2 (f : ℝ → ℝ → ℝ) (hf : Assumption1 f) (sA sB : ℝ) (hs : TwoDimSupply sA sB)
    (γ : ℝ) (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (cA cB : ℝ)
    (hmc : IsMarketClearing (typeSquare 1) (densityMeasure 1 f) sA sB cA cB)
    (hcB : 0 < cB) (hcB1 : cB < 1) (bt : ℝ) (hbt : cB < bt) (hbt1 : bt < 1)
    (h4 : (1 - γ) * (alpha5 f cA cB bt * sA + beta5 f cA cB bt * sB) < lhs4 f γ cA cB bt) :
    DamagesOptimal (typeSquare 1) (densityMeasure 1 f) sA sB (fun _ => 1) γ := by sorry

end ScreeningTollsDamages
