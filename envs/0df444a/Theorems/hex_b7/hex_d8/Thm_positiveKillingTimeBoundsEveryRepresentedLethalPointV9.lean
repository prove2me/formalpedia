-- Prove2me | Theorems.hex_b7.hex_d8.Thm_positiveKillingTimeBoundsEveryRepresentedLethalPointV9
-- name    : positiveKillingTimeBoundsEveryRepresentedLethalPointV9
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T12:10:47.255838+00:00
-- url     : https://prove2.me/theorems/b7d8a26c-3ad1-5e39-9ae2-a7f06a35bd98
-- title:
--   The killing time is positive and bounds every represented lethal atom
-- statement:
--   If survival forces all lethal prefixes to be empty and survival at time zero has probability one, the killing time is positive and cannot exceed any lethal point's label. The conclusion holds simultaneously for every atom representation on the same full-probability event.
-- source:
--   Kyprianou Chapter 6, Theorem 6.15, marked regeneration

import Definitions.hex_c2.hex_31.Def_SurvivalLaw
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
open MeasureTheory Set Filter Function Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem positiveKillingTimeBoundsEveryRepresentedLethalPointV9
    {W : Type} [MeasurableSpace W] (R : Measure W) [IsProbabilityMeasure R]
    (N : W → Measure (NNReal × ExcursionMarkV2)) (T : W → WithTop NNReal)
    (hT : Measurable T) (I : Set ExcursionMarkV2) (hI : MeasurableSet I)
    (v : Nat → NNReal) (hv : ∀ t : NNReal, ∀ l : WithTop NNReal, (t : WithTop NNReal) < l →
       ∃ k, t ≤ v k ∧ (v k : WithTop NNReal) < l)
    (hz : R {w | ((0:NNReal):WithTop NNReal) < T w} = 1)
    (hc : ∀ᵐ w ∂ R, ∀ k, (v k : WithTop NNReal) < T w → N w (Ioc 0 (v k) ×ˢ I) = 0) :
    ∀ᵐ w ∂ R, ((0:NNReal):WithTop NNReal) < T w ∧ ∀ A : Set (NNReal × ExcursionMarkV2),
      (∀ a ∈ A, 0 < a.1) → N w = Measure.sum (fun a : A => Measure.dirac a.val) →
        ∀ a ∈ A, a.2 ∈ I → T w ≤ (a.1 : WithTop NNReal) := by sorry
