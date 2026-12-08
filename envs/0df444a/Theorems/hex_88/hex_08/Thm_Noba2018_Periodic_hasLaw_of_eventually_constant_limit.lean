-- Prove2me | Theorems.hex_88.hex_08.Thm_Noba2018_Periodic_hasLaw_of_eventually_constant_limit
-- name    : Noba2018.Periodic.hasLaw_of_eventually_constant_limit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T18:00:23.987378+00:00
-- url     : https://prove2.me/theorems/8808dfa9-92a0-5004-b9d7-96c73a081468
-- title:
--   An eventual pointwise limit preserves a common distribution
-- statement:
--   If a sequence of random variables has one common distribution and is pointwise eventually equal to a measurable random variable, that variable has the same distribution.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Probability.HasLaw
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
noncomputable section
set_option autoImplicit false



/-- A pointwise eventually constant sequence of measurable random variables
having a common law keeps that law at its eventual value. -/

theorem Noba2018.Periodic.hasLaw_of_eventually_constant_limit {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] (P : Measure Ω) [IsFiniteMeasure P] (ν : Measure α)
    (K : ℕ → Ω → α) (Y : Ω → α)
    (hKm : ∀ n, Measurable (K n)) (hYm : Measurable Y)
    (hK : ∀ n, HasLaw (K n) ν P)
    (hEq : ∀ ω, ∀ᶠ n in atTop, K n ω = Y ω) :
    HasLaw Y ν P := by sorry
