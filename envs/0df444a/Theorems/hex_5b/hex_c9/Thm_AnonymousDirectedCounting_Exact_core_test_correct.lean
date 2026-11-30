-- Prove2me | Theorems.hex_5b.hex_c9.Thm_AnonymousDirectedCounting_Exact_core_test_correct
-- name    : AnonymousDirectedCounting.Exact.core_test_correct
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T11:23:12.997801+00:00
-- url     : https://prove2.me/theorems/5bc9fdb4-e41e-52f8-835e-f66cd5b9d539
-- title:
--   Theorem 1 (correctness part): the core candidate test
-- statement:
--   This is the correctness part of Theorem 1 (the core algorithm), stated for the candidate test itself.
--
--   Let $G$ be an admissible dynamic network on $n$ agents with $\ell\ge1$ leaders, and let $x$ be any agent. For a candidate $m$, the core algorithm runs the five-step candidate test at round $2m-1$ on the prefix of $x$'s vista ending at level $\mathcal L_m$ (final level $k=m$, node bound $m$, total candidate anonymity $m$). Then:
--
--   1. for every candidate $m$ with $\ell\le m<n$, the test rejects $m$ on the round-$(2m-1)$ vista of $x$;
--   2. the test accepts the true size $m=n$ on the round-$(2n-1)$ vista of $x$.
--
--   Rejection follows from the credit argument (Lemmas 2–4): each of the $h$ levels up to the anchor loses at least one unit of credit, while the nonflat levels after the anchor force at least $m-h$ units to remain. Acceptance follows from H4 (the prefix ending at $\mathcal L_n$ is full at round $2n-1$), the existence of a flat level, and Lemma 1.
--
--   **Formalization Note** `Accepts ℓ k m s` is the platform's Steps 1–5 predicate on a vista `s : History t`; the vista of agent $x$ at round $t$ is `history G t x`.
-- source:
--   Di Luna, Viglietta, Computation in Anonymous Directed Dynamic Networks, STOC 2027 submission #455, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/455.pdf, printed pp. 8-9 (PDF pp. 10-11), Theorem 1 and its proof (correctness part)

import Mathlib
import Definitions.hex_a7.hex_c4.Def_AnonymousDirectedCounting_Exact_Protocols
import Definitions.hex_b3.hex_23.Def_AnonymousDirectedCounting_Exact_LocalCost

set_option autoImplicit false

universe u

namespace AnonymousDirectedCounting.Exact

theorem core_test_correct {n : ℕ} (G : NetworkModel n) (hG : Admissible G) (x : Fin n) :
    (∀ m : ℕ, G.leaders.card ≤ m → m < n →
      ¬ Accepts G.leaders.card m m (history G (2 * m - 1) x)) ∧
    Accepts G.leaders.card n n (history G (2 * n - 1) x) := by sorry

end AnonymousDirectedCounting.Exact
