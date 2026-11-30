-- Prove2me | Theorems.hex_71.hex_40.Thm_IPPComplexities_Unconditional_Diag_machine
-- name    : IPPComplexities.Unconditional.Diag.machine
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:34:27.092441+00:00
-- url     : https://prove2.me/theorems/714026a0-8a78-457f-b906-8d913665c7b2
-- title:
--   The diagonal property is decidable in double-exponential time
-- statement:
--   Let $\Pi$ be the diagonal property (definition `IPPComplexities_Unconditional_DiagAlg`), obtained by a brute-force search, at each length $n$, for the first set of $2^{\lfloor n/4\rfloor}$ strings that is not separated by any short sampled verifier code.
--
--   There is a finite deterministic single-tape Turing machine $M$ (blank distinct from the two input symbols, one move or one write per step) and a constant $C>0$ such that, for every input $x\in\{0,1\}^*$, $M$ halts within
--
--   $$2^{2^{C(|x|+1)}}$$
--
--   steps and its halting verdict is $1$ exactly when $x\in\Pi$.
--
--   This is the decidability clause of Theorem 1.1 ("$\Pi$ is decidable in double-exponential time").
-- source:
--   Amit–Goldreich, On the Complexities of Interactive Proofs of Proximity, STOC 2027 submission #297, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/297.pdf, Theorem 1.1 (p. 1) and its proof (pp. 8–9: "we can find (in time $2^{2^n}$) a set $\Pi_n$")

import Definitions.hex_d1.hex_07.Def_IPPComplexities_Unconditional_DiagAlg

namespace IPPComplexities.Unconditional.Diag

/-- The diagonal property is decided by a finite single-tape machine in double-exponential time. -/
theorem machine : ∃ (M : Decider) (C : ℕ), 0 < C ∧
    DecidesWithin M LH (fun n => 2 ^ (2 ^ (C * (n + 1)))) := by sorry

end IPPComplexities.Unconditional.Diag
