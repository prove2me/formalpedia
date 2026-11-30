-- Prove2me | Theorems.hex_db.hex_2d.Thm_IPPComplexities_Unconditional_Diag_verifier_codeLaw
-- name    : IPPComplexities.Unconditional.Diag.verifier_codeLaw
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:46:56.804356+00:00
-- url     : https://prove2.me/theorems/db2dfc65-a125-5966-9f50-2233b6525fb4
-- title:
--   A resource-bounded verifier is a distribution on code trees
-- statement:
--   Let $W$ be an IPP verifier on inputs of length $n$ (definition `IPPComplexities_Unconditional_interaction`) whose every run against every prover makes at most $q$ queries and $c$ bits of communication, with $q+c\le\lfloor n/16\rfloor$. Then there is a probability distribution $\mu$ on code trees $T$ (definition `IPPComplexities_Unconditional_DiagCode`) such that, writing $\mathrm{run}_T(y,P)\in\{0,1\}$ for the verdict of $T$ on input $y$ against the table prover with table $P$:
--
--   1. for every $y$ and every table $P$, $\Pr[W(y)\text{ accepts with prover }P]=\mathbb E_{T\sim\mu}[\mathrm{run}_T(y,P)]$;
--   2. for every $y$ and every (possibly adaptive, randomized) prover $P^*$, there is a table $P<2^{\mathrm{slots}(n)}$ with
--   $$
--   \Pr[W(y)\text{ accepts with }P^*]\le \mathbb E_{T\sim\mu}[\mathrm{run}_T(y,P)].
--   $$
--
--   This reduces an arbitrary private-coin verifier of bounded complexity to a random code tree of bounded depth, against which deterministic table provers are optimal.
-- source:
--   Amit–Goldreich, On the Complexities of Interactive Proofs of Proximity, STOC 2027 submission #297, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/297.pdf, proof of Theorem 1.1 (pp. 8–9), verifier as a distribution over residual decision trees

import Definitions.hex_58.hex_da.Def_IPPComplexities_Unconditional_DiagLang
import Definitions.hex_21.hex_fc.Def_IPPComplexities_Unconditional_DiagCode

namespace IPPComplexities.Unconditional.Diag

/-- A resource-bounded verifier induces a law on code trees that reproduces acceptance against
every pure table prover, and against which every behavioral prover is dominated by a table prover. -/
theorem verifier_codeLaw (n : ℕ) (W : Verifier n) (q c : ℕ) (hB : Bounded W q c)
    (hd : q + c ≤ dep n) : ∃ μ : PMF (CT n),
      (∀ (y : Input n) (P : ℕ), verdictProbability W y (pureProver P) true =
          ∑ T, (μ T).toReal * (if runCT n T (idx (inputList y)) P then 1 else 0)) ∧
      (∀ (y : Input n) (Pb : Prover), ∃ P < 2 ^ slots n, verdictProbability W y Pb true ≤
          ∑ T, (μ T).toReal * (if runCT n T (idx (inputList y)) P then 1 else 0)) := by sorry

end IPPComplexities.Unconditional.Diag
