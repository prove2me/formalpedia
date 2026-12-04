-- Prove2me | Theorems.hex_92.hex_80.Thm_OAI_Computability_MultitapeWeakETH_optimal_exponent_of_weakETH
-- name    : OAI.Computability.MultitapeWeakETH.optimal_exponent_of_weakETH
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-01T21:58:58.770069+00:00
-- url     : https://prove2.me/theorems/92806244-e4a8-5983-bf19-790dfaa4baa5
-- title:
--   Under Weak ETH, the optimal logarithmic exponent of integer multiplication on multitape machines is $1/2$
-- statement:
--   Abstract (p. 1): “Under this hypothesis the optimal logarithmic exponent is therefore 1/2.” The introduction says (p. 1): “Under a hypothesis about the time needed to solve satisfiability, the square-root exponent is optimal.”
--
--   **Statement.** Assume `WeakETH`. A real number $r$ is *achievable* (`Achievable`) if there are a function $W : \mathbb{N} \to \mathbb{N}$ and a constant $C>0$ with $W(n) \le C\,n\,(1+\ln n)^{r}$ for all sufficiently large $n$, and one deterministic multitape machine which, for every $n>0$ and all $n$-bit operands $x, y$, started with $x$, a separator and $y$ on its input tape and all other tapes blank, halts within $W(n)$ steps with exactly the full $2n$-bit product on its output tape. Then $1/2$ is the greatest lower bound of the set of achievable exponents.
--
--   *Formalization note.* “Optimal logarithmic exponent” is read as the infimum: the statement does not say whether $r = 1/2$ itself is achievable, and the paper says that whether $O(n\sqrt{\log n})$ time is attainable remains open (p. 2). The factor $1+\ln n$ uses the natural logarithm, whereas the paper takes logarithms to base two. Achievability imposes no space bound, and for different $r$ the machines may differ. The whole statement, including that achievable exponents come arbitrarily close to $1/2$ or equal it, is made under `WeakETH`; the upper bound without that hypothesis is the statement of Theorem 1.1.
-- source:
--   OpenAI, The logarithmic exponent of integer multiplication on tapes, OpenAI Math Release preprint, November 24, 2026, https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-logarithmic-exponent-of-integer-multiplication-on-tapes-November-24-2026/paper.pdf, p. 1, Abstract and §1 (the optimal logarithmic exponent); Lean statement: OpenAI comparator challenge https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/MultitapeWeakETH.lean (result families 379 and 109), Apache License 2.0

import Definitions.hex_b1.hex_59.Def_OAIIntMulTapes
import Definitions.hex_d9.hex_f9.Def_OAIMultitapeWeakETH

namespace OAI.Computability.MultitapeWeakETH

theorem optimal_exponent_of_weakETH (weak : WeakETH) :
    IsGLB {r | Achievable r} (1 / 2 : ℝ) := by
  sorry

end OAI.Computability.MultitapeWeakETH
