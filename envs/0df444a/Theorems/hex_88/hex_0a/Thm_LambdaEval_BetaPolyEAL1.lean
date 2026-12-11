-- Prove2me | Theorems.hex_88.hex_0a.Thm_LambdaEval_BetaPolyEAL1
-- name    : LambdaEval.BetaPolyEAL1
-- status  : Open
-- author  : @LeeeeT
-- created : 2026-12-11T14:02:18.680595+00:00
-- url     : https://prove2.me/theorems/880ab17a-8e61-5ee8-8923-5048eb6f538f
-- title:
--   Depth-1 EAL terms normalize in time polynomial in input size, $\beta$-steps and output size
-- statement:
--   There exist a binary Turing machine $M$ and a polynomial $p \in \mathbb N[X]$ with the following property. Let $t$ be a closed λ-term that is EAL-typable with box depth at most $1$, and suppose that $t$ reaches a β-normal term $\mathit{nf}$ by some sequence of exactly $L$ β-steps (reduction anywhere, including under abstractions). Then $M$, started on the binary code $\ulcorner t\urcorner$, halts within
--
--   $$p\big(|\ulcorner t\urcorner| + L + |\ulcorner \mathit{nf}\urcorner|\big)$$
--
--   steps with $\ulcorner \mathit{nf}\urcorner$ as output.
--
--   Because the bound must hold for every normalizing sequence, it is in effect a bound in the length of the shortest one.
-- source:
--   Open problem posed for this mission (2026). The closest prior result is Accattoli and Dal Lago, (Leftmost-outermost) beta reduction is invariant, indeed, LMCS 12(1), 2016, https://arxiv.org/abs/1601.01233, which fixes the leftmost-outermost strategy.

import Definitions.hex_86.hex_df.Def_LambdaEval_EALTyping
import Definitions.hex_a5.hex_dd.Def_LambdaEval_Complexity

namespace LambdaEval
theorem BetaPolyEAL1 :
    ∃ p, LambdaEvalWithin
      (Bound.fragment (IsEALTypable 1) ⊓ (Bound.reductionCost BetaStep).poly p) := by sorry
end LambdaEval
