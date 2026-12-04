-- Prove2me | Theorems.hex_71.hex_85.Thm_OAI_Computability_NearSquareRoot_uniformIntegerMultiplication
-- name    : OAI.Computability.NearSquareRoot.uniformIntegerMultiplication
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-01T21:58:20.222176+00:00
-- url     : https://prove2.me/theorems/718562d3-00fc-5c14-b8ad-e5031e92e913
-- title:
--   Theorem 1.1 — one multiplier for all lengths in time $n(1+\log n)^{1/2+o(1)}$ with $O(n)$ visited cells
-- statement:
--   Theorem 1.1 (p. 1): “There is a deterministic multitape Turing machine that computes the full product of two $n$-bit integers in worst-case time at most $n(1 + \log n)^{1/2+o(1)}$, visiting $O(n)$ tape cells.”
--
--   **Statement** (`UniformWorstCaseSpec`). There exist finite sets of symbols, states and tape names, an injective map of bits to symbols, a separator and a blank (distinct from each other and from the bit symbols), an input tape and an output tape, a start state, one deterministic transition rule, a function $W : \mathbb{N} \to \mathbb{N}$ and a constant $S$ such that:
--
--   1. for some real sequence $\delta_n \to 0$, $W(n) \le n\,(1+\ln n)^{1/2+\delta_n}$ for all sufficiently large $n$;
--   2. for every $n>0$, $W(n)$ is the largest halting time of the machine over all pairs of inputs of length $n$;
--   3. for every $n>0$ and all bit lists $x, y$ of length $n$, the machine, started with $x$, the separator and $y$ on the input tape and all other tapes blank, halts; the output tape then holds exactly a bit list $z$ of length $2n$ whose value is the product of the values of $x$ and $y$ (most significant bit first); and the run visits at most $S n$ cells, counted over all tapes.
--
--   *Formalization note.* The bound is written with the natural logarithm $\ln n$, whereas the paper states that all logarithms are to base two. The exponent $1/2+o(1)$ is a sequence $\delta_n \to 0$. At halting the output tape holds the product in cells $0, \dots, 2n-1$ and is blank everywhere else, which asks more than the paper's prescribed contiguous interval. The input and output tapes may coincide, and the visited cells include those of the input and output tapes. Nothing is asserted at $n = 0$.
-- source:
--   OpenAI, The logarithmic exponent of integer multiplication on tapes, OpenAI Math Release preprint, November 24, 2026, https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-logarithmic-exponent-of-integer-multiplication-on-tapes-November-24-2026/paper.pdf, p. 1, Theorem 1.1; Lean statement: OpenAI comparator challenge https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/NearSquareRootMultiplication.lean (result families 379 and 109), Apache License 2.0

import Definitions.hex_b1.hex_59.Def_OAIIntMulTapes

namespace OAI.Computability.NearSquareRoot

theorem uniformIntegerMultiplication : UniformWorstCaseSpec := by
  sorry

end OAI.Computability.NearSquareRoot
