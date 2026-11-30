-- Prove2me | Theorems.hex_95.hex_fd.Thm_TwoOptAllExp_TSP_tour_structure
-- name    : TwoOptAllExp.TSP.tour_structure
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T02:58:27.628962+00:00
-- url     : https://prove2.me/theorems/95fdca19-c199-5894-a503-7b887f67f7a7
-- title:
--   The states of a tour of $G_n$ are valid and determine the tour
-- statement:
--   Every tour of $G_n$ is described by its states (§4.3, p. 17, and the "only if" direction of Lemma 11).
--
--   Let $n\ge1$ and let $H$ be the edge set of a Hamiltonian cycle of $G_n$. Let $s=\mathrm{st}(H)$ be the states of $H$ (Definition 10). Then
--
--   1. $s$ is an assignment of states (each state takes one of its admissible values, and non-existing symbols are $0$);
--   2. $s$ satisfies the four validity conditions of Lemma 11;
--   3. the edge set determined by $s$ (fixed edges of Observation 8 and the pairings of Figs. 5 and 6) is exactly $H$.
--
--   In particular the tours of $G_n$ correspond to the valid assignments of states.
-- source:
--   Heimann, Hoang, Hougardy, Closing All-Exp Gaps in Local Search for the TSP and Maximum Constraint Assignment (STOC 2027 #112), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/112.pdf, §4.3, Definition 10 and Lemma 11, pp. 16-18

import Mathlib
import Definitions.hex_21.hex_01.Def_TwoOptAllExp_TSP_States

namespace TwoOptAllExp.TSP

/-- §4.3, p. 17, and Lemma 11 ("only if"): the states of a tour of `G_n` form a valid assignment
that determines the tour. -/
theorem tour_structure (n : ℕ) (hn : 1 ≤ n) (H : Finset (Sym2 (Vtx n))) (hH : IsTourOf (G n) H) :
    IsAssignment n (statesOf n H) ∧ ValidStates n (statesOf n H) ∧ tourOf n (statesOf n H) = H := by sorry

end TwoOptAllExp.TSP
