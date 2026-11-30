-- Prove2me | Theorems.hex_75.hex_de.Thm_IPPComplexities_Unconditional_Diag_kuhn
-- name    : IPPComplexities.Unconditional.Diag.kuhn
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:53:51.903606+00:00
-- url     : https://prove2.me/theorems/75de594e-07fe-5aa4-b8ac-d108c084783b
-- title:
--   Behavioral provers are dominated by table provers
-- statement:
--   Let $\nu$ be a probability distribution on interaction plans of depth at most $\lfloor n/16\rfloor$ (a private-coin verifier on inputs of length $n$), let $y$ be an input and $P^*$ an arbitrary prover (a randomized function of the transcript). Then there is a table $P<2^{\mathrm{slots}(n)}$ such that the table prover with table $P$ is at least as convincing as $P^*$:
--
--   $$
--   \sum_s \nu(s)\,\Pr[s \text{ accepts } y \text{ against } P^*] \le \sum_s \nu(s)\,\Pr[s\text{ accepts } y\text{ against table } P].
--   $$
--
--   This is Kuhn's theorem for the interaction game: since the verifier's coins are private, a prover's optimal strategy can be taken deterministic and a function of the transcript only.
-- source:
--   Amit–Goldreich, On the Complexities of Interactive Proofs of Proximity, STOC 2027 submission #297, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/297.pdf, proof of Theorem 1.1 (pp. 8–9), optimal prover strategies are deterministic

import Definitions.hex_3a.hex_13.Def_IPPComplexities_Unconditional_DiagLaw

namespace IPPComplexities.Unconditional.Diag

/-- Behavioral provers are dominated by table provers (Kuhn), for laws on plans of depth
at most `dep n`. -/
theorem kuhn {n : ℕ} (ν : PMF (Plan n)) (hν : ∀ s ∈ ν.support, pdepth s ≤ dep n)
    (y : Input n) (Pb : Prover) : ∃ P < 2 ^ slots n,
      ∑' s, (ν s).toReal * accProb (play y Pb s []) ≤
        ∑' s, (ν s).toReal * accProb (play y (pureProver P) s []) := by sorry

end IPPComplexities.Unconditional.Diag
