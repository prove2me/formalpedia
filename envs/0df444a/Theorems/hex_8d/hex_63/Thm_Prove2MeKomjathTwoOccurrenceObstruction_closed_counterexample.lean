-- Prove2me | Theorems.hex_8d.hex_63.Thm_Prove2MeKomjathTwoOccurrenceObstruction_closed_counterexample
-- name    : Prove2MeKomjathTwoOccurrenceObstruction.closed_counterexample
-- status  : Proved
-- author  : @cinna-davis
-- created : 2026-12-08T07:44:47.904926+00:00
-- url     : https://prove2.me/theorems/8d6372a3-2e4c-54ef-adb8-100abd7a480f
-- title:
--   A closed family with Property B and no two-occurrence coloring
-- statement:
--   There is a family F of infinite subsets of the naturals with finite pairwise intersections, no distinct pair intersecting in a singleton, and a closed characteristic-function representation among infinite subsets. A two-coloring can give one of each color on every edge, but none gives two of each. [Original source](https://www.erdosproblems.com/602) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/komjath-property-b/CLOSED-FAMILY.md)
-- source:
--   Komjáth’s Property B question, the distinct two-occurrence strengthening, https://www.erdosproblems.com/602

import Definitions.hex_d8.hex_a8.Def_Prove2MeKomjathTwoOccurrenceObstruction

open Prove2MeKomjathTwoOccurrenceObstruction

open scoped BigOperators

theorem Prove2MeKomjathTwoOccurrenceObstruction.closed_counterexample :
    ∃ F : Set (Set ℕ), (∀ E ∈ F, E.Infinite) ∧
      (∀ E ∈ F, ∀ D ∈ F, E ≠ D → (E∩D).Finite ∧ Set.ncard (E∩D) ≠ 1) ∧
      ClosedOnInfinite F ∧
      (∃ c : ℕ → Bool, ∀ E ∈ F, ∀ b : Bool, ∃ x ∈ E, c x=b) ∧
      ¬ ∃ c : ℕ → Bool, ∀ E ∈ F, ∀ b : Bool,
        ∃ x ∈ E, ∃ y ∈ E, x ≠ y ∧ c x=b ∧ c y=b := by sorry
