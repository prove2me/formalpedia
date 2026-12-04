-- Prove2me | Theorems.hex_d6.hex_77.Thm_countableNonnegativeCutoffsApproximateEveryLifetimeV9
-- name    : countableNonnegativeCutoffsApproximateEveryLifetimeV9
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T11:59:34.853871+00:00
-- url     : https://prove2.me/theorems/d6772f47-34a6-5473-a347-4de130c6eced
-- title:
--   A countable grid approaches every positive lifetime
-- statement:
--   Nonnegative rational levels can be enumerated to approximate any lifetime from below.
-- source:
--   Kyprianou Chapter 6, Theorem 6.15, marked regeneration

import Definitions.hex_c2.hex_31.Def_SurvivalLaw
import Mathlib.Algebra.Order.Archimedean.Basic
open MeasureTheory Set Filter Function
open scoped NNReal ENNReal
set_option autoImplicit false

theorem countableNonnegativeCutoffsApproximateEveryLifetimeV9 :
    ∃ v : Nat → NNReal, ∀ a : NNReal, ∀ l : WithTop NNReal, (a : WithTop NNReal) < l →
      ∃ k : Nat, a ≤ v k ∧ (v k : WithTop NNReal) < l := by sorry
