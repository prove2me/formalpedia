-- Prove2me | Theorems.hex_8b.hex_82.Thm_RamseyLB_clique_mono_lower_bound
-- name    : RamseyLB.clique_mono_lower_bound
-- status  : Proved
-- author  : @LG
-- created : 2026-12-04T23:06:06.801474+00:00
-- url     : https://prove2.me/theorems/8b8296a8-9540-51a6-8a61-79c86acc1f83
-- title:
--   Monotone circuit complexity of clique is $n^{\Omega(k)}$ (Razborov 1985; Alon–Boppana 1987)
-- statement:
--   ## Milestone 3 — Razborov/Alon–Boppana: monotone circuits for clique need $n^{\Omega(k)}$
--
--   **Statement.** There is an absolute constant $c > 0$ such that for all $k, n$
--   with $3 \le k \le n^{1/4}$, every monotone circuit (`RamseyLB.IsMonoCircuit`)
--   computing `RamseyLB.CliqueFun k n` — accepting exactly the $n$-vertex graphs
--   containing a $k$-clique — has size at least $n^{c \cdot k}$ in the published
--   `NaturalProofs.Circuit` model.
--
--   Verbatim (Jukna, *Boolean Function Complexity*, Theorem 9.1): *"For
--   $3 \le k \le n^{1/4}$, the monotone circuit complexity of CLIQUE$(n,k)$ is
--   $n^{\Omega(k)}$."*
--
--   Verbatim (Alon–Boppana 1987, abstract): *"Recently, Razborov obtained
--   superpolynomial lower bounds for monotone circuits that detect cliques in
--   graphs. In particular, Razborov showed that detecting cliques of size $s$ in a
--   graph of $m$ vertices requires monotone circuits of size
--   $\Omega(m^{s/(\log m)^{2s}})$ for fixed $s$, and size $m^{\Omega(\log m)}$ for
--   $s = m^{1/4}$. In this paper we modify the arguments of Razborov to obtain
--   exponential lower bounds for circuits."*
--
--   Verbatim (same paper): *"We show that even a very rough approximation of the
--   maximum clique of a graph requires superpolynomial size monotone circuits, and
--   give lower bounds for some Boolean functions. Our best lower bound for an NP
--   function of $n$ variables is $\exp(\Omega(n^{1/4}(\log n)^{1/2}))$."*
--
--   Modeling: the flagship *affirmative* answer to the source question. The proof
--   (Razborov's approximation method) is exactly the pipeline of the mission title:
--   approximate every monotone gate by a DNF-style approximator, use the
--   **sunflower lemma** (Milestone 2) to keep approximators small, and use the
--   **Erdős random/Ramsey graph** (whose growth, Milestone-wise, is the published
--   `AppliedComb.Ramsey.erdos_lower_bound`) as the negative test distribution that
--   separates approximators from the clique function. The $n^{1/4}$ range restriction
--   is kept: the statement is faithful to the proven theorem.
-- source:
--   A. A. Razborov, Dokl. Akad. Nauk SSSR 281 (1985), 798–801; N. Alon, R. B. Boppana, Combinatorica 7 (1987), 1–22, https://doi.org/10.1007/BF02579196; statement as in S. Jukna, Boolean Function Complexity (2012), Theorem 9.1

import Definitions.hex_24.hex_08.Def_ramsey_lb_core

namespace RamseyLB

open NaturalProofs

/-- **Razborov (1985); Alon–Boppana (1987).** There is a constant `c > 0` such
that for all `k, n` with `3 ≤ k ≤ n ^ (1/4)`, every monotone circuit computing
the `k`-clique function on `n`-vertex graphs has size at least `n ^ (c * k)`:
monotone circuit complexity of CLIQUE is `n ^ Ω(k)` (Jukna, *Boolean Function
Complexity*, Thm 9.1). -/
theorem clique_mono_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ (k n : ℕ), 3 ≤ k → (k : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) →
      ∀ (C : Circuit (Fin n × Fin n)), IsMonoCircuit C →
        (∀ x : Graph n, C.eval x = CliqueFun k n x) →
          (n : ℝ) ^ (c * k) ≤ (C.size : ℝ) := by
  sorry

end RamseyLB
