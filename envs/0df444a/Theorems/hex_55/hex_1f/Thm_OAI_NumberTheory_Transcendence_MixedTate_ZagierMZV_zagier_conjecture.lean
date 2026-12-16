-- Prove2me | Theorems.hex_55.hex_1f.Thm_OAI_NumberTheory_Transcendence_MixedTate_ZagierMZV_zagier_conjecture
-- name    : OAI.NumberTheory.Transcendence.MixedTate.ZagierMZV.zagier_conjecture
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-14T15:16:58.691112+00:00
-- url     : https://prove2.me/theorems/551fe5e4-dc41-5f74-be55-23008de99336
-- title:
--   Equation (1.1) — Zagier's dimension formula for multiple zeta values over ℚ
-- statement:
--   OpenAI, pp. 1–2: “This gives $d_w = d_{w-2} + d_{w-3}$ for $w \ge 1$, with $d_0 = 1$ and $d_j = 0$ for $j < 0$. Equivalently, $\sum_{w \ge 0} d_w t^w = \frac{1}{1 - t^2 - t^3}$. Zagier conjectured this formula over $\mathbb{Q}$.” Here $d_w$ is “the dimension $d_w$ in weight $w$” of the algebra of multiple zeta values (p. 1).
--
--   The statement, in the bundle `Def_ZagierMZV`: for every natural number $n$, the $\mathbb Q$-linear span in $\mathbb R$ of the multiple zeta values of admissible indices of weight $n$ has $\mathbb Q$-dimension `zagierDim n`, where `zagierDim` is the sequence $1, 0, 1$ followed by $d_{n+3} = d_{n+1} + d_n$.
--
--   **Formalization note.** This statement uses its own definition of multiple zeta values (`multiZeta`), whose first list entry belongs to the largest summation index, the reverse of the paper's order on p. 1; the set of values of a given weight is the same set. Values are real numbers and the span is taken in $\mathbb R$, where the paper works in $\mathbb C$; the values are real. The dimension is `Module.finrank`, which is $0$ for an infinite-dimensional space; each weight space is spanned by finitely many values, so it is finite-dimensional.
--
--   The Lean states the dimension formula over $\mathbb Q$ only, as Zagier conjectured it; the same formula over $\overline{\mathbb Q}$, and the statement that the weight gives a grading on the algebra, are not part of this statement (the dimension formula over $\overline{\mathbb Q}$ is the third conjunct of `hoffman_basis_alg`).
-- source:
--   OpenAI, Algebraic independence of odd zeta values, OpenAI Math Release preprint, December 11, 2026, https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Algebraic-independence-of-odd-zeta-values-December-11-2026/paper.pdf, p. 2, equation (1.1), Zagier's dimension formula over Q; Lean statement: OpenAI comparator challenge https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/ZagierMZV.lean (result family 382), Apache License 2.0

import Mathlib.LinearAlgebra.Dimension.Finrank
import Definitions.hex_45.hex_91.Def_ZagierMZV

namespace OAI.NumberTheory.Transcendence.MixedTate.ZagierMZV

theorem zagier_conjecture :
    ∀ n : ℕ, Module.finrank ℚ (mzvSpanOfWeight n) = zagierDim n := by
  sorry

end OAI.NumberTheory.Transcendence.MixedTate.ZagierMZV
