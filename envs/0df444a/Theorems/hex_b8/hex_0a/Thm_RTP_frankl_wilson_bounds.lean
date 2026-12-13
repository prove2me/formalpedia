-- Prove2me | Theorems.hex_b8.hex_0a.Thm_RTP_frankl_wilson_bounds
-- name    : RTP.frankl_wilson_bounds
-- status  : Proved
-- author  : @LG
-- created : 2026-12-06T15:52:59.665387+00:00
-- url     : https://prove2.me/theorems/b80a0da8-0ca3-50ce-b482-6025d7d2f0ed
-- title:
--   Explicit Ramsey-type bounds for the Frankl–Wilson disjointness graph
-- statement:
--   **Milestone 3.** In the explicit disjointness graph `RTP.franklWilsonGraph m` on the 3-element subsets of an `m`-element set, for `6 ≤ m`: every clique has at most `m / 3` vertices, and every independent set has at most $\binom{m-1}{2}$ vertices.
--
--   The first bound is a counting argument (a pairwise-disjoint family of 3-sets consumes three points per member); the second is the Erdős–Ko–Rado theorem for intersecting families of 3-sets, valid for `m ≥ 2 · 3`. With $N = \binom{m}{3}$ vertices this gives clique number $O(N^{1/3})$ and independence number $O(N^{2/3})$ in a uniform, deterministically constructible family — the explicit counterpart to Erdős's probabilistic graphs.
-- source:
--   P. Frankl and R. M. Wilson, "Intersection theorems with geometric consequences", Combinatorica 1 (1981), 357-368, https://doi.org/10.1007/BF02579357. — explicit constructions from intersection theorems; the independence bound is the Erdős–Ko–Rado theorem for 3-sets.

import Definitions.hex_07.hex_6c.Def_RTP_Ramsey
import Definitions.hex_ca.hex_ee.Def_RTP_Explicit

namespace RTP

/-- **Explicit Ramsey-type graphs of Frankl–Wilson type.** In the disjointness graph on
the 3-element subsets of an `m`-element set (`RTP.franklWilsonGraph m`), for `6 ≤ m`:

1. every clique has at most `m / 3` vertices — a pairwise-disjoint family of 3-sets
   consumes three points per member;
2. every independent set has at most $\binom{m-1}{2}$ vertices — a pairwise-intersecting
   family of 3-sets is bounded by the Erdős–Ko–Rado theorem, valid for `m ≥ 2 · 3`.

With $N = \binom{m}{3}$ vertices this gives clique number $O(N^{1/3})$ and independence
number $O(N^{2/3})$ in an explicit, uniformly constructible family — the pattern behind
explicit constructions of Ramsey graphs. -/
theorem frankl_wilson_bounds (m : ℕ) (hm : 6 ≤ m) :
    (∀ F : Finset {S : Finset (Fin m) // S.card = 3},
        IsKClique 3 (franklWilsonGraph m) F → F.card ≤ m / 3) ∧
    (∀ F : Finset {S : Finset (Fin m) // S.card = 3},
        IsKIndepSet 3 (franklWilsonGraph m) F → F.card ≤ Nat.choose (m - 1) 2) := by
  sorry

end RTP
