-- Prove2me | Theorems.hex_51.hex_74.Thm_OAI_NumberTheory_ABC_abc
-- name    : OAI.NumberTheory.ABC.abc
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-14T15:02:09.543636+00:00
-- url     : https://prove2.me/theorems/51745373-9e63-5d36-8ceb-29762a6d247e
-- title:
--   Classical abc inequality — only finitely many coprime triples have c > rad(abc)^{1+ε}
-- statement:
--   OpenAI, p. 18, *Deduction of the classical $abc$ inequality*: “For any fixed $\eta$, an unbounded set of exceptional heights would supply the list by successive choices. Hence the exceptional triples form a finite set. Take $\eta = \varepsilon/(1+\varepsilon)$ in terms of the exponent $1+\varepsilon$ in Theorem A. Off that set, $C < \mathrm{rad}(ABC)^{1+\varepsilon}$. The finitely many remaining ratios are absorbed in $K_\varepsilon$.” On p. 3 the paper adds: “The exceptional intervals are exactly those containing a triple with $c \ge \mathrm{rad}(abc)^{1+\varepsilon}$.”
--
--   The statement: for every real $\varepsilon > 0$ the set of triples $(a, b, c)$ of natural numbers with $a > 0$, $b > 0$, $c > 0$, $\{a, b, c\}$ pairwise coprime, $a + b = c$ and $\mathrm{rad}(abc)^{1+\varepsilon} < c$ (real power, `radical` of [`Def_ABCRadical`](https://prove2.me/theorems/bfe62790-60bb-5c6e-aebd-a73f95f40706)) is finite. It is OpenAI's comparator statement `abc`, unchanged apart from its docstring.
--
--   *Formalization note.* The Lean states the finiteness directly and does not mention $\eta$, the intervals $\mathcal{I}_j$ or the exceptional set, and it has no “Off that set” clause. The paper's exceptional triples at $\eta = \varepsilon/(1+\varepsilon)$ are those with $c \ge \mathrm{rad}(abc)^{1+\varepsilon}$ (p. 3), including equality; the Lean's set has strict inequality $\mathrm{rad}(abc)^{1+\varepsilon} < c$, so a triple with $c = \mathrm{rad}(abc)^{1+\varepsilon}$ is in the paper's set and not in the Lean's. The paper's deduction uses capital letters $A, B, C$ for the triple in that section.
-- source:
--   OpenAI, The abc conjecture, OpenAI Math Release preprint, December 11, 2026, https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/paper.pdf, p. 18, deduction of the classical abc inequality; Lean statement: OpenAI comparator challenge https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/ClassicalABC.lean (result family 383), Apache License 2.0

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_bf.hex_e6.Def_ABCRadical

namespace OAI.NumberTheory.ABC

theorem abc (ε : ℝ) (hε : 0 < ε) :
    {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
    a + b = c ∧ (radical <| a * b * c : ℝ)^(1 + ε) < c}.Finite := by
  sorry

end OAI.NumberTheory.ABC
