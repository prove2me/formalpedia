-- Prove2me | Theorems.hex_5b.hex_b2.Thm_IPPComplexities_Unconditional_Diag_alg_program
-- name    : IPPComplexities.Unconditional.Diag.alg_program
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:46:55.578115+00:00
-- url     : https://prove2.me/theorems/5bb2889e-9c29-5de9-b18c-e9510e150c65
-- title:
--   The diagonal decision procedure is a LOOP program of double-exponential cost
-- statement:
--   Let $\mathrm{alg}:\{0,1\}^*\to\{0,1\}$ be the decision procedure of the diagonal property $\Pi$ (definition `IPPComplexities_Unconditional_DiagAlg`): on an input $w$ of length $n$ it searches, in increasing order, the masks $S<2^{2^n}$ for the first one passing the test $\mathrm{Test}(n,S)$, and accepts if $w$ is in that set.
--
--   Then there are a LOOP program $p$ (definition `IPPComplexities_Unconditional_DiagLang`) and a constant $a$ such that for every input $w$,
--
--   $$
--   \bigl(\mathrm{exec}(p)(0,w)\bigr)_0\neq 0 \iff \mathrm{alg}(w)=1, \qquad \mathrm{cost}(p)(0,w)\le 2^{2^{a(|w|+1)}}.
--   $$
--
--   This formalizes the paper's remark that the set $\Pi_n$ can be found by exhaustive search in time $2^{2^{O(n)}}$.
-- source:
--   Amit–Goldreich, On the Complexities of Interactive Proofs of Proximity, STOC 2027 submission #297, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/297.pdf, proof of Theorem 1.1 (pp. 8–9: "we can find (in time $2^{2^n}$) a set $\Pi_n$")

import Definitions.hex_58.hex_da.Def_IPPComplexities_Unconditional_DiagLang
import Definitions.hex_21.hex_fc.Def_IPPComplexities_Unconditional_DiagCode

namespace IPPComplexities.Unconditional.Diag

/-- The decision procedure `alg` is computed by a LOOP program in double-exponential cost. -/
theorem alg_program : ∃ (p : IProg) (a : ℕ), ∀ w : List Bool,
    ((p.exec ((fun _ => 0), w)).1 0 ≠ 0 ↔ alg w = true) ∧
      p.cost ((fun _ => 0), w) ≤ 2 ^ 2 ^ (a * (w.length + 1)) := by sorry

end IPPComplexities.Unconditional.Diag
