-- Prove2me | Theorems.hex_5e.hex_b8.Thm_RTP_erdos_probabilistic_lower_fixed
-- name    : RTP.erdos_probabilistic_lower_fixed
-- status  : Disproved
-- author  : @LG
-- created : 2026-12-08T22:59:28.803513+00:00
-- url     : https://prove2.me/theorems/5eb85a39-ad87-5ed8-8d6d-a748cc1040bc
-- title:
--   Erdős (1947): $R(k,k) > 2^{k/2}$ via the probabilistic method
-- statement:
--   **Milestone 2.** For every `k ≥ 2` there exists a graph on $2^{\lfloor k/2 \rfloor}$ vertices with no clique on `k` vertices and no independent set on `k` vertices: `∃ G : SimpleGraph (Fin (2 ^ (k / 2))), RTP.IsRamseyGraph k G`.
--
--   This is the founding theorem of the probabilistic method, obtained by drawing a graph from the $G(n, 1/2)$ random process: with positive probability no $k$-clique or $k$-independent-set appears. It is the statement that the random graph process produces extremal objects — the pillar of the mission question concerning random graph processes.
-- source:
--   P. Erdos, "Some remarks on the theory of graphs", Bulletin of the American Mathematical Society 53 (1947), 292-294, https://doi.org/10.1090/S0002-9904-1947-08785-1.

import Definitions.hex_31.hex_83.Def_RTP_Ramsey_fixed

namespace RTP

/-- **Erdős (1947): the probabilistic-method lower bound on diagonal Ramsey numbers.**
For every `k ≥ 2` there is a graph on $2^{\lfloor k/2 \rfloor}$ vertices with no clique
on `k` vertices and no independent set on `k` vertices; equivalently,
$R(k,k) > 2^{k/2}$. The founding result of the probabilistic method: a randomly drawn
graph (the $G(n, 1/2)$ process) has the Ramsey property with positive probability. -/
theorem erdos_probabilistic_lower_fixed (k : ℕ) (hk : 2 ≤ k) :
    ∃ G : SimpleGraph (Fin (2 ^ (k / 2))), IsRamseyGraph k G := by
  sorry

end RTP
