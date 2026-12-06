-- Prove2me | Theorems.hex_5f.hex_53.Thm_Kyprianou_Ch09_McKean_splitRunningInfimumAtPotentialStop
-- name    : Kyprianou.Ch09.McKean.splitRunningInfimumAtPotentialStop
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T19:02:58.310542+00:00
-- url     : https://prove2.me/theorems/5f537a20-a63a-58bd-9084-b2c26f0c661f
-- title:
--   Running infimum decomposition and equality of the truncated infimum
-- statement:
--   A path's infimum to the horizon is bounded above by its infimum after any earlier time, with rebasing. Equality holds when that time is at a new low. If all earlier values are at or above a given reward level, the two infima agree when capped at that level even without new contact.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Mathlib.Topology.Order.WithTop
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.Linarith

open Set
open scoped NNReal
set_option autoImplicit false

/-- An inclusive running infimum is no greater than the infimum rebased
at a time within the horizon. It equals that rebased infimum if the
contact point is no higher than any earlier value. The infima truncated
at a reward level likewise agree if earlier values are at least that level. -/

theorem Kyprianou.Ch09.McKean.splitRunningInfimumAtPotentialStop (f : ℝ≥0 → ℝ) (t : ℝ≥0) (T : WithTop ℝ≥0)
    (hT : (t : WithTop ℝ≥0) ≤ T)
    (hBdd : BddBelow (f '' {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ T})) :
    let I := sInf (f '' {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ T})
    let R := T - (t : WithTop ℝ≥0)
    let J := sInf ((fun u : ℝ≥0 => f (t + u) - f t) ''
      {u : ℝ≥0 | (u : WithTop ℝ≥0) ≤ R})
    I ≤ f t + J ∧ ((∀ s < t, f t ≤ f s) → I = f t + J) ∧
      (∀ a : ℝ, (∀ s < t, a ≤ f s) → min a I = min a (f t + J)) := by sorry
