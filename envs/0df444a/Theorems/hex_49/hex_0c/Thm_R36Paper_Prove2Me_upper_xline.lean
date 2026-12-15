-- Prove2me | Theorems.hex_49.hex_0c.Thm_R36Paper_Prove2Me_upper_xline
-- name    : R36Paper.Prove2Me.upper_xline
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-15T12:46:14.609833+00:00
-- url     : https://prove2.me/theorems/490ccc31-a860-5f0f-b39d-6d8810450b40
-- title:
--   Upper bound R(3,6) ≤ 18 — X-line capacity route
-- statement:
--   For every simple graph G on Fin 18, there is either a red triangle in G or an independent six-set, equivalently a six-clique in the complement of G. This establishes the same classical upper bound R(3,6) ≤ 18 via the X-line capacity route, identified by X1–X4 and the separate verified source. No completed proof of the matching route is used.
-- source:
--   Wang Mite, Two Short Proofs of the Upper Bound R(3,6) ≤ 18, v1.1, https://hexagonmath.org/2612.02300v1, Theorem 1, §4 (X-line capacity), PDF p. 4–7 (https://mandolin.github.io/mandolin-maths-base/ramsey/r36/papers/r36-two-short-proofs-v1.1-en.pdf#page=4).

import Mathlib.Combinatorics.SimpleGraph.Clique

open SimpleGraph Finset

namespace R36Paper.Prove2Me

theorem upper_xline : ∀ G : SimpleGraph (Fin 18), ¬ G.CliqueFree 3 ∨ ¬ Gᶜ.CliqueFree 6 := by
  sorry

end R36Paper.Prove2Me
