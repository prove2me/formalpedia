-- Prove2me | Theorems.hex_74.hex_71.Thm_BinaryTreeAutomata_Automaton_weightedTotal_eq
-- name    : BinaryTreeAutomata.Automaton.weightedTotal_eq
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-11-28T07:22:27.421599+00:00
-- url     : https://prove2.me/theorems/74717959-1ef9-453f-936a-5f6cbc66dde0
-- title:
--   Semiring dynamic programming counts weighted accepted markings of a deterministic tree automaton
-- statement:
--   For a deterministic binary tree automaton with a hidden Boolean mark at every leaf, its materialized state tables evaluate the semiring sum of the products of the leaf weights over exactly the accepted markings. Each marking contributes once, even when distinct markings lead to the same state.
-- source:
--   Chakraborty, Ordyniak and Siebertz, Model Checking for Metric Extensions of Monadic Second-Order Logic, arXiv:2610.41974, Definition 2.7 and Theorem 2.8, pp. 16-17. Auxiliary bit-complexity lemma.

import Mathlib
import Definitions.hex_73.hex_a6.Def_BinaryTreeAutomata_WeightedMarkings
open BinaryTreeAutomata
variable {L B R : Type} [Semiring R]

namespace BinaryTreeAutomata.Automaton

theorem weightedTotal_eq (A : Automaton (L × Bool) B) (w : L → Bool → R) (t : Term L B) :
    A.weightedTotal w t =
      ∑ z : t.Marking, if A.accept (A.eval (t.marked z)) then t.markingWeight w z else 0 := by sorry

end BinaryTreeAutomata.Automaton
