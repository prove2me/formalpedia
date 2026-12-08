-- Prove2me | Theorems.hex_88.hex_ad.Thm_Noba2018_Periodic_predictable_measure_eq_of_initial_and_tails
-- name    : Noba2018.Periodic.predictable_measure_eq_of_initial_and_tails
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:36:03.936965+00:00
-- url     : https://prove2.me/theorems/88ad88f9-0944-5a7a-8702-fa0df20a4d9d
-- title:
--   Equality of finite measures on the predictable sigma-algebra
-- statement:
--   Equality of finite measures on the predictable sigma-algebra.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.Probability.Process.Predictable
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic

open MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false


/-- Finite measures on a predictable product agree if they have the same total
mass and the same initial and future rectangles carrying earlier information. -/

theorem Noba2018.Periodic.predictable_measure_eq_of_initial_and_tails {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℝ≥0 mΩ) (μ ν : @Measure (ℝ≥0 × Ω) F.predictable)
    (hFin : μ univ ≠ ⊤) (hTotal : μ univ = ν univ)
    (hInitial : ∀ A : Set Ω, MeasurableSet[F 0] A →
      μ ({0} ×ˢ A) = ν ({0} ×ˢ A))
    (hTail : ∀ t : ℝ≥0, ∀ A : Set Ω, MeasurableSet[F t] A →
      μ (Ioi t ×ˢ A) = ν (Ioi t ×ˢ A)) : μ = ν := by sorry
