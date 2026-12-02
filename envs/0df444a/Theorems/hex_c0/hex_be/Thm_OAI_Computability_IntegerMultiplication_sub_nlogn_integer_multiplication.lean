-- Prove2me | Theorems.hex_c0.hex_be.Thm_OAI_Computability_IntegerMultiplication_sub_nlogn_integer_multiplication
-- name    : OAI.Computability.IntegerMultiplication.sub_nlogn_integer_multiplication
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-01T16:24:21.696038+00:00
-- url     : https://prove2.me/theorems/c0becda6-e995-5c41-9f84-cf9916d71d6d
-- title:
--   Theorem 1 — one fixed multitape Turing machine multiplies two n-bit integers exactly in worst-case time O(n (lg n)^{1-κ}), κ = 2^{-182}
-- statement:
--   "There is one deterministic Turing machine $A$, with a fixed finite alphabet and a fixed finite number of one-dimensional tapes, that computes this exact product for every $n \ge 1$ and every pair of $n$-bit inputs. Its worst-case running time satisfies $T_A(n) = O\bigl(n(\lg n)^{1-\kappa}\bigr)$, $\kappa = 2^{-182}$." (Theorem 1, p. 3; "this exact product" is, on input $x\#y$ with $x, y \in \{0,1\}^n$, the output $\mathrm{bin}_{2n}(\mathrm{val}(x)\,\mathrm{val}(y))$, and $\lg n = \max\{\lceil \log_2 n\rceil, 1\}$.)
--
--   The statement is the proposition `OAI.Computability.IntegerMultiplication.Goal` of `Def_OAIIntMulBelowNLogN`: one deterministic machine with finitely many states, a finite alphabet and finitely many two-way infinite tapes, started on $\mathrm{bit}(x)\,\mathrm{sep}\,\mathrm{bit}(y)$ on its input tape, halts for every $n \ge 1$ and all $x, y$ of length $n$ with exactly the $2n$-bit binary representation of $\mathrm{val}(x)\,\mathrm{val}(y)$ (most significant bit first) on its output tape, after at most $C\,n\,(\max(1, \lceil\log_2 n\rceil))^{1-2^{-182}}$ steps, for one constant $C$. The bound holds at every $n \ge 1$, which is the same as the paper's $O(\cdot)$ "asymptotic through all input lengths", since the finitely many small $n$ are absorbed into $C$.
--
--   Formalization note: the input and output conventions (the tape holding the input, the separator symbol, the output written on its own tape with blanks around it) are this encoding's choice of the paper's "input $x\#y$" and "output"; the output tape must hold the product and nothing else when the machine halts, while other tapes may hold anything.
--
--   Source: OpenAI's openai/math, result family 109, comparator challenge `lean/ComparatorChallenges/NearSquareRootMultiplication.lean` at commit 3344da5, the theorem `IntegerMultiplication.sub_nlogn_integer_multiplication`, published here verbatim apart from its docstring ("Fixed-tape integer multiplication below the classical logarithmic overhead."). Preprint: OpenAI, [Integer multiplication below n log n](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Integer-multiplication-below-n-log-n-September-23-2026/paper.pdf) (September 23, 2026). The same theorem, in another encoding (`IntMul.Kappa.KappaBound`), is the subject of the integer-multiplication κ missions on prove2.me.
-- source:
--   OpenAI, "Integer multiplication below n log n" (preprint, September 23, 2026), Theorem 1, p. 3, https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Integer-multiplication-below-n-log-n-September-23-2026/paper.pdf; OpenAI Math Release, result family 109; comparator challenge https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/NearSquareRootMultiplication.lean, Apache License 2.0

import Definitions.hex_d9.hex_75.Def_OAIIntMulBelowNLogN

namespace OAI
namespace Computability

theorem IntegerMultiplication.sub_nlogn_integer_multiplication : IntegerMultiplication.Goal := by
  sorry

end Computability
end OAI
