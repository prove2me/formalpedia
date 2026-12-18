-- Prove2me | Theorems.hex_73.hex_8f.Thm_ScreeningTollsDamages_example_2
-- name    : ScreeningTollsDamages.example_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:59:15.392898+00:00
-- url     : https://prove2.me/theorems/738fdd27-34a7-51c2-a352-b57dc714ef85
-- title:
--   Example 2 — for $f_\lambda\propto e^{\lambda ab}$: no damages for $\lambda\le 0$, damages for all large $\lambda$
-- statement:
--   Let $\gamma = 0$, $f_\lambda(a,b) \propto e^{\lambda a b}$ on $[0,1]^2$, fix $c_B^* \in (0,1)$, and let the supplies be the masses of $A$ and $B$ allocated by the toll mechanism with tolls $c_A^* = 0$ and $c_B^*$. Then for every $\lambda \le 0$ this toll mechanism is optimal among feasible mechanisms satisfying Assumption 2 and every optimal such mechanism gives quality $1$ to almost every participating type (so the optimal mechanism does not use damages), and there is $\Lambda$ such that for every $\lambda \ge \Lambda$ some feasible mechanism has strictly larger welfare than every feasible undamaged mechanism.
--
--   Differences from the source:
--   - reading: for all λ ≤ 0 the optimal mechanism does not use damages → the toll mechanism with tolls 0 and c_B* is optimal among feasible Assumption-2 mechanisms, and every optimal Assumption-2 mechanism gives quality 1 to almost every participating type; reason: D.2 derives this clause from Theorem 1 ('the market-clearing toll mechanism is optimal, and hence the optimal mechanism does not use damages'), and Theorem 1 restricts the designer to Assumption 2
--   - generalization: for all sufficiently large λ the optimal mechanism uses damages → some feasible mechanism has a strictly larger objective than every feasible mechanism that does not use damages; reason: this implies that every optimal mechanism (if one exists) uses damages without presupposing that an optimum exists; it is what the proof (D.2 via Corollary 1) establishes: a damaged mechanism strictly improves on the market-clearing toll mechanism, the best undamaged one
--   - encoding: supplies equal to the masses cleared by the tolls 0 and c_B*; f_λ ∝ e^{λab} → s_A(λ), s_B(λ) the masses allocated by the toll mechanism; f_λ normalized to integrate to 1 on [0,1]²; reason: no instance changes
-- source:
--   Filip Tokarski, Screening with Tolls and Damages, arXiv:2508.04456v6, Example 2, p. 20 (verified in Appendix D.2, pp. 56-57)

import Mathlib
import Definitions.hex_62.hex_ec.Def_ScreeningTollsDamages_Mechanism
import Definitions.hex_a6.hex_34.Def_ScreeningTollsDamages_PiecewiseCkOn
import Definitions.hex_66.hex_b2.Def_ScreeningTollsDamages_Assumption1
import Definitions.hex_f8.hex_9f.Def_ScreeningTollsDamages_tollMech
import Definitions.hex_e8.hex_5b.Def_ScreeningTollsDamages_example1Density

namespace ScreeningTollsDamages

open Mechanism

/-- **Example 2** (arXiv:2508.04456v6, Example 2, p. 20; verified in Appendix D.2). Assume tolls
are fully wasteful, `γ = 0`. For each `λ ∈ ℝ`, consider the density `f_λ(a, b) ∝ e^{λab}` on
`[0, 1]²`. Fix `c_B^* ∈ (0, 1)`. For each `λ`, choose supplies equal to the masses cleared by the
tolls `c_A^* = 0` and `c_B^*`. Then, for all `λ ≤ 0`, the optimal mechanism does not use damages,
while, for all sufficiently large `λ`, the optimal mechanism uses damages.

**Formalization Note** The supplies are `s_A(λ), s_B(λ)`, the masses of `A` and `B` allocated by
the toll mechanism `{(A, 1, 0), (B, 1, c_B^*)}` under `f_λ`. For `λ ≤ 0` the claim is read as in
D.2, which invokes Theorem 1: this toll mechanism is optimal among feasible mechanisms whose
quality rule satisfies Assumption 2, and every optimal such mechanism gives quality `1` to
almost every participating type (a damage on a null set of types changes nothing). "Uses damages" (large `λ`): some feasible mechanism has
strictly larger welfare than every feasible mechanism without damages. -/
theorem example_2 (cB : ℝ) (hcB : 0 < cB) (hcB1 : cB < 1) :
    (∀ lam : ℝ, lam ≤ 0 →
      IsOptimalIn (Assumption2 1) (typeSquare 1) (densityMeasure 1 (example2Density lam))
        (allocMass (densityMeasure 1 (example2Density lam)) (typeSquare 1) (tollMech 0 cB) Good.A).toReal
        (allocMass (densityMeasure 1 (example2Density lam)) (typeSquare 1) (tollMech 0 cB) Good.B).toReal
        (fun _ => 1) 0 (tollMech 0 cB) ∧
      ∀ M : Mechanism,
        IsOptimalIn (Assumption2 1) (typeSquare 1) (densityMeasure 1 (example2Density lam))
          (allocMass (densityMeasure 1 (example2Density lam)) (typeSquare 1) (tollMech 0 cB) Good.A).toReal
          (allocMass (densityMeasure 1 (example2Density lam)) (typeSquare 1) (tollMech 0 cB) Good.B).toReal
          (fun _ => 1) 0 M →
        densityMeasure 1 (example2Density lam)
          {q | q ∈ typeSquare 1 ∧ M.good q ≠ none ∧ M.qual q ≠ 1} = 0) ∧
    ∃ Λ : ℝ, ∀ lam : ℝ, Λ ≤ lam →
      DamagesOptimal (typeSquare 1) (densityMeasure 1 (example2Density lam))
        (allocMass (densityMeasure 1 (example2Density lam)) (typeSquare 1) (tollMech 0 cB) Good.A).toReal
        (allocMass (densityMeasure 1 (example2Density lam)) (typeSquare 1) (tollMech 0 cB) Good.B).toReal
        (fun _ => 1) 0 := by sorry

end ScreeningTollsDamages
