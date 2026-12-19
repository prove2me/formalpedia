-- Prove2me | Theorems.hex_bf.hex_20.Thm_AbcLean_Goal_abc_finite
-- name    : AbcLean.Goal.abc_finite
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-19T13:01:54.851923+00:00
-- url     : https://prove2.me/theorems/bf203c3f-9a9f-571b-a1f2-f3765c3b3eea
-- title:
--   The $abc$ conjecture as a finiteness statement
-- statement:
--   The **`abc` conjecture as a finiteness statement** says that, for a fixed exponent, only finitely many coprime additive triples violate the `abc` inequality.
--
--   Let `\varepsilon > 0` be a real number. For positive integers `a`, `b`, `c` with `a + b = c` and `\gcd(a,b)=1`, write `\operatorname{rad}(m) = \prod_{p \mid m} p` for the radical of a positive integer `m`. The statement asserts that the set
--
--   $$
--   \left\{\, (a,b,c) \in \mathbb{N}^{3} \;:\; a > 0,\ b > 0,\ \gcd(a,b)=1,\ a+b=c,\ \operatorname{rad}(abc)^{1+\varepsilon} < c \,\right\}
--   $$
--
--   is finite. Equivalently, for each fixed `\varepsilon > 0` there is a bound beyond which no coprime additive triple has `c` larger than `\operatorname{rad}(abc)^{1+\varepsilon}`. This is the form in which the conjecture is most often applied: to prove that a Diophantine equation has only finitely many solutions, one shows that its solutions would otherwise produce an unbounded family of such triples.
--
--   **Formalization Note** The statement is the release's own declaration `Statements.abc_finite`, copied verbatim. The set is a set comprehension over `ℕ × ℕ × ℕ`, so it is a set of triples and not of values; finiteness is `Set.Finite`. The comparison is between the real number `((radical (a * b * c) : ℕ) : ℝ) ^ (1 + ε)` and the natural number `c`, coerced to the reals. The hypotheses are satisfiable, so the set is not empty by construction and the statement is not vacuous.
-- source:
--   https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/Statements.lean#L81-L86 - abc-lean (https://github.com/lsernau/abc-lean), commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, Apache-2.0, (c) 2026 Anthropic, PBC; a rewriting of the public Lean release of Alpoge et al. (https://math.mit.edu/~drew/alpoge-anon-claude/). The Lean text and its comments were written by Claude (AI); the simplification is by Luke Sernau, with Claude.

import Mathlib
open UniqueFactorizationMonoid

namespace AbcLean.Goal
theorem abc_finite :
  ∀ {ε : ℝ} (hε : 0 < ε),
    {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ a.Coprime b ∧ a + b = c ∧
      ((radical (a * b * c) : ℕ) : ℝ) ^ (1 + ε) < c}.Finite := by sorry
end AbcLean.Goal
