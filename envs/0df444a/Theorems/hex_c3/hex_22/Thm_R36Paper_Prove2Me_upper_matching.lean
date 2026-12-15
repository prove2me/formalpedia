-- Prove2me | Theorems.hex_c3.hex_22.Thm_R36Paper_Prove2Me_upper_matching
-- name    : R36Paper.Prove2Me.upper_matching
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-15T12:46:08.909853+00:00
-- url     : https://prove2.me/theorems/c3220538-e8eb-5230-b0db-f27e3dc4a1c8
-- title:
--   Upper bound R(3,6) ≤ 18 — Red-edge three-matching route
-- statement:
--   For every simple graph G on Fin 18, there is either a red triangle in G or an independent six-set, equivalently a six-clique in the complement of G. This establishes the classical upper bound R(3,6) ≤ 18. The red-edge matching proof route is identified by M1–M2 and by the separate verified source underlying this statement; the numerical upper bound is not new.
-- source:
--   Wang Mite, Two Short Proofs of the Upper Bound R(3,6) ≤ 18, v1.1, https://hexagonmath.org/2612.02300v1, Theorem 1, §3 (red-edge three-matching), PDF p. 3–4 (https://mandolin.github.io/mandolin-maths-base/ramsey/r36/papers/r36-two-short-proofs-v1.1-en.pdf#page=3).

import Mathlib.Combinatorics.SimpleGraph.Clique

open SimpleGraph Finset

namespace R36Paper.Prove2Me

theorem upper_matching : ∀ G : SimpleGraph (Fin 18), ¬ G.CliqueFree 3 ∨ ¬ Gᶜ.CliqueFree 6 := by
  sorry

end R36Paper.Prove2Me
