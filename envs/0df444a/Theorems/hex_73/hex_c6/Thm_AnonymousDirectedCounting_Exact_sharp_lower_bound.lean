-- Prove2me | Theorems.hex_73.hex_c6.Thm_AnonymousDirectedCounting_Exact_sharp_lower_bound
-- name    : AnonymousDirectedCounting.Exact.sharp_lower_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T11:23:24.692219+00:00
-- url     : https://prove2.me/theorems/73c65bde-87f0-5645-be93-82431e6e36e6
-- title:
--   Theorem 2 (lower bound): no protocol terminates before $T(n,\ell)$
-- statement:
--   This is the lower-bound part of Theorem 2.
--
--   Let $T(n,\ell)$ be as in Theorem 2. For every deterministic anonymous protocol that solves Counting on all admissible dynamic networks (with arbitrary state space and local computation), and for all $1\le\ell\le n$, there is an admissible dynamic network with $n$ agents and $\ell$ leaders on which not all agents have halted before round $T(n,\ell)$.
--
--   The witnesses are the constructions of Appendix D: two all-leader paths for $n=\ell$, two paths with a terminal loop for $\ell=1<n$, and the networks of Theorem 4 for $n>\ell\ge2$. In each case a designated agent has the same vista through round $T(n,\ell)-1$ in two networks of different sizes with the same leader count; its state is a function of its vista, so it cannot have halted with a correct output in both.
--
--   **Formalization Note** `AllHalted A G t` states that every agent's output is set by round $t$; halted cells are frozen, so the statement is equivalent to a lower bound on the termination round.
-- source:
--   Di Luna, Viglietta, STOC 2027 submission #455, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/455.pdf, Theorem 2 (printed p. 11, PDF p. 13); Appendix D (printed pp. 20-22, PDF pp. 22-25)

import Mathlib
import Definitions.hex_a7.hex_c4.Def_AnonymousDirectedCounting_Exact_Protocols
import Definitions.hex_b3.hex_23.Def_AnonymousDirectedCounting_Exact_LocalCost

set_option autoImplicit false

universe u

namespace AnonymousDirectedCounting.Exact

theorem sharp_lower_bound :
    ∀ (S : Type u) (A : Protocol S), SolvesCounting A →
      ∀ n ell : ℕ, 1 ≤ ell → ell ≤ n →
        ∃ G : NetworkModel n, Admissible G ∧ G.leaders.card = ell ∧
          ∀ t : ℕ, AllHalted A G t → sharpTime n ell ≤ t := by sorry

end AnonymousDirectedCounting.Exact
