-- Prove2me | Theorems.hex_51.hex_df.Thm_WassermanFaust_subgraphClass_pair
-- name    : WassermanFaust.subgraphClass_pair
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:08:13.612588+00:00
-- url     : https://prove2.me/theorems/51df1530-669c-520a-aa08-b90f9e23401e
-- title:
--   The dyad on {a, b} has the type given by the arcs a → b and b → a
-- statement:
--   The dyad on `{a, b}` has the type given by the arcs `a → b` and `b → a`.
--
--   _Role:_ part of a Lean formalisation of results from S. Wasserman and K. Faust, Social Network Analysis: Methods and Applications (1994): Davis's clustering theorems 6.1–6.2, the Cartwright–Harary structure theorem, Flament's triangle criterion, Freeman's degree centralization bound, and the dyad census moments of the Bernoulli random digraph. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/WassermanFaust/WassermanFaust/Bernoulli.lean#L110-L125

import Mathlib
import Definitions.hex_36.hex_3e.Def_WF_Bernoulli

open Finset MeasureTheory ProbabilityTheory
open WassermanFaust
open HollandLeinhardt
variable {g : ℕ}

theorem WassermanFaust.subgraphClass_pair {Ω : Type*} (X : Ω → Fin g → Fin g → Bool) (ω : Ω) {a b : Fin g}
    (hab : a ≠ b) : subgraphClass 2 X ω {a, b} = dyadOf (X ω a b) (X ω b a) := by sorry
