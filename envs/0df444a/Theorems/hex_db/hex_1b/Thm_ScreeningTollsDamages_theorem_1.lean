-- Prove2me | Theorems.hex_db.hex_1b.Thm_ScreeningTollsDamages_theorem_1
-- name    : ScreeningTollsDamages.theorem_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:59:31.46549+00:00
-- url     : https://prove2.me/theorems/db1b9b98-8c9e-52a0-8d42-c8524e5fe8c4
-- title:
--   Theorem 1 — increasing conditional inverse anti-hazard rates make the market-clearing toll mechanism optimal
-- statement:
--   Suppose Assumptions 1 and 2 hold, $s_A, s_B > 0$, $s_A + s_B \le 1$, $\gamma \in [0,1]$, and the conditional inverse anti-hazard rates $F_{A|B}(a|b)/f_{A|B}(a|b)$ and $F_{B|A}(b|a)/f_{B|A}(b|a)$ (2) are increasing in $a$ and $b$, with at least one of the two monotonicities strict for each ratio. Then the optimal mechanism offers only two options, undamaged $A$ and $B$ with tolls $c_A^*$ and $c_B^*$ chosen so that the whole supply of both goods is allocated: market-clearing tolls $c_A^*, c_B^* \ge 0$ exist, the toll mechanism $\{(A,1,c_A^*), (B,1,c_B^*)\}$ is optimal among feasible mechanisms satisfying Assumption 2, and every optimal such mechanism agrees with it for $F$-almost every type.
--
--   Differences from the source:
--   - reading: the optimal mechanism offers only two options: undamaged A and B with tolls c_A*, c_B*, chosen so that the whole supply of both goods is allocated → market-clearing tolls c_A*, c_B* ≥ 0 exist, the toll mechanism {(A,1,c_A*), (B,1,c_B*)} is optimal among feasible Assumption-2 mechanisms, and every optimal Assumption-2 mechanism agrees with it F-almost everywhere (good, quality 1, toll); reason: a mechanism can be changed on an F-null set of types (e.g. the indifferent types on the boundary or the outside-option margin) without changing the objective, so the optimum is unique only up to null sets; the toll mechanism's tie-breaking on null sets is immaterial
--   - reading: for each ratio at least one of the two monotonicities is strict → each ratio is strictly increasing in its own variable for every value of the other, or strictly increasing in the conditioning variable for every positive value of its own variable; reason: at a = 0 the ratio ∫_0^a f(t,b) dt / f(a,b) equals 0 for every b (likewise at b = 0 for the other ratio), so strictness in the conditioning variable cannot hold on that slice; the independent case (p. 15) and Example 2 (Appendix D.2) are instances of this reading
--   - encoding: F with Lipschitz density f; conditional inverse anti-hazard rates F_{A|B}(a|b)/f_{A|B}(a|b), F_{B|A}(b|a)/f_{B|A}(b|a) → the measure with density f on [0,1]² (Lipschitz for the max-norm); ∫_0^a f(t,b) dt / f(a,b) and ∫_0^b f(a,t) dt / f(a,b); reason: f_{A|B}(a|b) = f(a,b)/f_B(b) and F_{A|B}(a|b) = ∫_0^a f(t,b) dt / f_B(b), so the positive marginal cancels; Lipschitz continuity does not depend on the norm of ℝ²
--   - encoding: deterministic direct mechanism (c, x, y) with the integrals (O) and (S) → measurable toll and quality rules and measurable allocation sets {y = A}, {y = B}; the toll in (O) counts for participating types only (κ(∅) = 0); reason: the integrals in (O) and (S) presuppose measurability; Appendix A (p. 35) gives the outside option toll 0; no instance changes
-- source:
--   Filip Tokarski, Screening with Tolls and Damages, arXiv:2508.04456v6, Theorem 1, p. 14

import Mathlib
import Definitions.hex_62.hex_ec.Def_ScreeningTollsDamages_Mechanism
import Definitions.hex_a6.hex_34.Def_ScreeningTollsDamages_PiecewiseCkOn
import Definitions.hex_66.hex_b2.Def_ScreeningTollsDamages_Assumption1
import Definitions.hex_f8.hex_9f.Def_ScreeningTollsDamages_tollMech

namespace ScreeningTollsDamages

open Mechanism

/-- **Theorem 1** (arXiv:2508.04456v6, Theorem 1, p. 14). Suppose Assumptions 1 and 2 hold and
that the inverse anti-hazard rates of the conditional distributions,
`F_{A|B}(a|b)/f_{A|B}(a|b)` and `F_{B|A}(b|a)/f_{B|A}(b|a)` (2), are increasing in `a` and `b`,
and for each ratio at least one of the two monotonicities is strict. Then the optimal mechanism
offers only two options: undamaged goods `A` and `B` with tolls of `c_A^*` and `c_B^*`,
respectively. These tolls are chosen so that the whole supply of both goods is allocated.

**Formalization Note** Standing assumptions (pp. 6-7, 10): `s_A, s_B > 0`, `s_A + s_B ≤ 1`,
`γ ∈ [0, 1]`; the designer maximizes (O) over feasible mechanisms whose quality rule satisfies
Assumption 2. Conclusion: market-clearing tolls `c_A^*, c_B^* ≥ 0` exist (the toll mechanism
allocates exactly `s_A` and `s_B`), the toll mechanism `{(A, 1, c_A^*), (B, 1, c_B^*)}` is
optimal, and every optimal mechanism coincides with it for `F`-almost every type (same good,
quality `1` and the same toll for every participating type). Strictness of a ratio in its conditioning variable is required where the ratio is not
identically zero (see `AntiHazardShape`). -/
theorem theorem_1 (f : ℝ → ℝ → ℝ) (hf : Assumption1 f) (sA sB : ℝ) (hs : TwoDimSupply sA sB)
    (γ : ℝ) (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (hAH : AntiHazardCondition f) :
    ∃ cA cB : ℝ, IsMarketClearing (typeSquare 1) (densityMeasure 1 f) sA sB cA cB ∧
      IsOptimalIn (Assumption2 1) (typeSquare 1) (densityMeasure 1 f) sA sB (fun _ => 1) γ
        (tollMech cA cB) ∧
      ∀ M : Mechanism,
        IsOptimalIn (Assumption2 1) (typeSquare 1) (densityMeasure 1 f) sA sB (fun _ => 1) γ M →
          ∀ᵐ q ∂(densityMeasure 1 f), M.good q = (tollMech cA cB).good q ∧
            (M.good q ≠ none → M.qual q = 1 ∧ M.toll q = (tollMech cA cB).toll q) := by sorry

end ScreeningTollsDamages
