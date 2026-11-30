-- Prove2me | Theorems.hex_ac.hex_9e.Thm_DirectedGlobalMincut_Sampling_solver_substitution
-- name    : DirectedGlobalMincut.Sampling.solver_substitution
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T05:13:05.325518+00:00
-- url     : https://prove2.me/theorems/ac9e015e-04ec-46fb-887e-0ca8ad4479e2
-- title:
--   Substituting a fast max-flow solver into a max-flow oracle reduction
-- statement:
--   This is the generic step behind the sentence after Theorem 1.1: plugging an almost-linear maximum-flow algorithm into the reduction gives an $m^{1+o(1)}$-time algorithm.
--
--   Let $S$ be a deterministic oracle-free integer-RAM program satisfying the fast maximum-flow contract `FastMaximumFlow`. That is, on every valid instance it halts with an integral maximum flow, and on instances with capacities at most $(n+m+2)^b$ it runs in time $K_\varepsilon (n+m+2)^{1+\varepsilon}$ for every $\varepsilon>0$ with logarithmic-width words. Let $P$ with constants $K,k$, word width and capacity exponent be an oracle reduction that is correct on the input domain with parameters $b,a$, in the sense of `ReductionCorrect`. Then there are a constant $K_0>0$ and a possibly larger word width such that, for every input $(G,W,w)$ in the domain:
--
--   1. $P$ is still `ReductionCorrect` with the new width.
--   2. The actual two-procedure execution, in which every maximum-flow query of $P$ suspends $P$ and runs $S$ on the query (charging input and answer copying), satisfies `SubstitutionCorrect`. Every random outcome halts within $\lceil K_0(m+1)^2\rceil$ steps and total work, uses logarithmic-width words, and returns exactly the output of $P$ run against the oracle computed by $S$. The success probability is at least $1-n^{-a}$.
--   3. For every $\varepsilon>0$ there are $C>0$ and $N$ such that, whenever $m\ge N$, the total executed work of the substituted algorithm is at most
--
--   $$C\,m^{1+\varepsilon}.$$
--
--   Together with the oracle reduction and the existence of a fast solver, this gives `FullMincutTarget`.
--
--   **Formalization Note** The statement is independent of graph algorithms. It concerns only the simulation semantics `substitutionRun` of the published integer RAM and the resource bounds in `ReductionCorrect` and `FastMaximumFlow`.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, sentence after Theorem 1.1, p. 1 (using [vdBCK+23]); https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_27.hex_88.Def_DirectedGlobalMincut_Sampling_IntegerReduction

namespace DirectedGlobalMincut.Sampling

theorem solver_substitution (S : IntegerProgram) (hS : FastMaximumFlow S) (b a : ℕ)
    (hb : 1 ≤ b) (ha : 1 ≤ a) (P : IntegerProgram) (K : ℝ) (k width exponent : ℕ) (hK : 0 < K)
    (hP : ∀ n m (G : Graph n m) W w, InputDomain b G W w →
      ReductionCorrect P K k width exponent a G W w) :
    ∃ (K0 : ℝ) (width' : ℕ), 0 < K0 ∧
      (∀ n m (G : Graph n m) W w, InputDomain b G W w →
        ReductionCorrect P K k width' exponent a G W w ∧
        SubstitutionCorrect P S K0 K k a width' G W w) ∧
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ,
        ∀ n m (G : Graph n m) W w, InputDomain b G W w → N ≤ m →
          ∀ c, (substitutionRun P S c (encGlobal G W w) (standaloneClock K0 m)).totalWork ≤
            C * (m : ℝ) ^ (1 + ε) := by sorry

end DirectedGlobalMincut.Sampling
