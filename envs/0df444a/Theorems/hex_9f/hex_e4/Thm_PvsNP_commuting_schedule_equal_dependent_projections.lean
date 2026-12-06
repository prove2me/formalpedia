-- Prove2me | Theorems.hex_9f.hex_e4.Thm_PvsNP_commuting_schedule_equal_dependent_projections
-- name    : PvsNP.commuting_schedule_equal_dependent_projections
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T17:38:20.77423+00:00
-- url     : https://prove2.me/theorems/9fe4d0ce-61f1-5244-9fe6-838886f09a85
-- title:
--   Dependent action-pair projections determine commuting executions
-- statement:
--   Suppose independence of action labels is symmetric and irreflexive, and the total state transformations of independent actions commute. If two finite schedules agree after erasing every label except each pair of dependent labels, including repeated labels in a pair, then the two schedules yield equal final states from every initial state.
-- source:
--   Semantic direction of Mazurkiewicz trace equivalence, https://doi.org/10.1007/978-0-387-09766-4_491

import Mathlib

theorem PvsNP.commuting_schedule_equal_dependent_projections {A State : Type} [DecidableEq A] (I : A → A → Prop)
    (symmetric : ∀ ⦃a b⦄, I a b → I b a) (irreflexive : ∀ a, ¬ I a a)
    (action : A → State → State)
    (commute : ∀ a b, I a b → Function.Commute (action a) (action b))
    (left right : List A)
    (same : ∀ a b, ¬ I a b →
      left.filter (fun x => decide (x = a ∨ x = b)) =
        right.filter (fun x => decide (x = a ∨ x = b)))
    (initial : State) :
    left.foldl (fun state a => action a state) initial =
      right.foldl (fun state a => action a state) initial := by sorry
