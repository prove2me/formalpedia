-- Prove2me | Theorems.hex_b2.hex_3c.Thm_PluralismPairwise_Main_example_4
-- name    : PluralismPairwise.Main.example_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:42:10.247683+00:00
-- url     : https://prove2.me/theorems/b23c7eb9-7d60-55a0-bd3b-d766548263a8
-- title:
--   Example 4 — separable rationalization misinterprets proportionality (corrected: aggregator premise)
-- statement:
--   For $0<\varepsilon<1/4$ in the explicit two-input instance, assume a permutation-invariant unanimous aggregator is balanced sign-responsive and, at the example's balanced evidence profile $z^0$ (entries $\pm1/2$ according to the output at $x_2$), satisfies $\phi(z^0+2\varepsilon\mathbf 1)>\phi(z^0-2\varepsilon\mathbf 1)$. The proportionality model has the same strictly positive decisiveness at both queries, hence favors $a$ at both for every $\beta>0$. The recipient-$a$ priority is a perfect separable rationalization, every such rationalization uniquely selects $F^{aa}$, the four source utility formulas hold, the selected regret is $1/2-2\varepsilon$, and the largest regret is $1/2+2\varepsilon$ at $F^{bb}$.
--
--   Differences from the source:
--   - correction: the source assumes only balanced sign-responsiveness → Lean also assumes $\phi(z^0+2\varepsilon\mathbf 1)>\phi(z^0-2\varepsilon\mathbf 1)$ at the example's profile; reason: the appendix replaces $\phi(-z^+)$ by $-\phi(z^+)$ without an oddness premise; a balanced sign-responsive aggregator with $\phi(z^0-2\varepsilon\mathbf 1)\ge\phi(z^0+2\varepsilon\mathbf 1)$ makes $\kappa\le0$, and given balanced sign-responsiveness the added inequality is exactly equivalent to $\kappa>0$
--   - encoding: the source uses named recipients and rules → Lean uses the corresponding `Fin 2` task and four rule constants; reason: all displayed utilities, responses, selections, and regrets are preserved
-- source:
--   arXiv:2607.02672v2, Example 4 and Appendix B.6, pp. 19 and 48--49 (PDF 20 and 49--50)

import Definitions.hex_2a.hex_a6.Def_PluralismPairwise_Main_Core

namespace PluralismPairwise.Main

/-- arXiv:2607.02672v2, Example 4 and Appendix B.6, pp. 19 and 48--49
(PDF 20 and 49--50), with the comparison needed for the appendix's sign step: at the
example's balanced profile `z⁰` (value `-1/2` or `1/2` according to the output at `x₂`),
`φ(z⁰ + 2ε·1) > φ(z⁰ - 2ε·1)`. -/
theorem example_4 (epsilon : ℝ) (heps : epsilon ∈ Set.Ioo (0 : ℝ) (1 / 4))
    (h : LinkFunction) (phi : RuleAggregator BinaryRule)
    (hperm : PermutationInvariant phi) (hunanimous : Unanimous phi)
    (hbalanced : BalancedSignResponsive phi)
    (hshift : phi (fun F => (if F 1 = 0 then -(1 / 2 : ℝ) else 1 / 2) + 2 * epsilon) >
      phi (fun F => (if F 1 = 0 then -(1 / 2 : ℝ) else 1 / 2) - 2 * epsilon)) :
    let q1 : Query (Fin 2) (fun _ => Fin 2) := ⟨0, 0, 1⟩
    let q2 : Query (Fin 2) (fun _ => Fin 2) := ⟨1, 0, 1⟩
    0 < decisiveness phi (example4Model epsilon) q1 ∧
    decisiveness phi (example4Model epsilon) q1 = decisiveness phi (example4Model epsilon) q2 ∧
    (∀ beta, 0 < beta →
      zeroResponse h beta phi (example4Model epsilon) q1 .prefer >
        zeroResponse h beta phi (example4Model epsilon) q1 .reverse ∧
      zeroResponse h beta phi (example4Model epsilon) q2 .prefer >
        zeroResponse h beta phi (example4Model epsilon) q2 .reverse) ∧
    PerfectlySeparableModel recipientAModel ∧
    IsPerfectSeparableRationalization h phi (example4Model epsilon) recipientAModel ∧
    (∀ (I' : Type) (_ : Fintype I') (M' : PriorityModel I' BinaryRule),
      IsPerfectSeparableRationalization h phi (example4Model epsilon) M' →
      argMaxOn Set.univ (aggregateUtility M') = {Faa}) ∧
    biasedProportional2 epsilon Faa = -(1 / 2 : ℝ) + 2 * epsilon - 2 * epsilon ^ 2 ∧
    biasedProportional2 epsilon Fbb = -(1 / 2 : ℝ) - 2 * epsilon - 2 * epsilon ^ 2 ∧
    biasedProportional2 epsilon Fab = -2 * epsilon ^ 2 ∧
    biasedProportional2 epsilon Fba = -2 * epsilon ^ 2 ∧
    regret (example4Model epsilon) Faa = 1 / 2 - 2 * epsilon ∧
    regret (example4Model epsilon) Fbb = 1 / 2 + 2 * epsilon ∧
    (∀ F, regret (example4Model epsilon) F ≤ regret (example4Model epsilon) Fbb) := by sorry

end PluralismPairwise.Main
