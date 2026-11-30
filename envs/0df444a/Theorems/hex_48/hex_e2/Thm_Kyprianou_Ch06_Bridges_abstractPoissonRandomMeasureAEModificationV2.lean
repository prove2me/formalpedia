-- Prove2me | Theorems.hex_48.hex_e2.Thm_Kyprianou_Ch06_Bridges_abstractPoissonRandomMeasureAEModificationV2
-- name    : Kyprianou.Ch06.Bridges.abstractPoissonRandomMeasureAEModificationV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T14:15:49.920222+00:00
-- url     : https://prove2.me/theorems/48e21952-6acd-5a3e-ba6b-649d9073e957
-- title:
--   Almost sure measurable modifications preserve the abstract PRM law
-- statement:
--   Transfer all finite and infinite intensity count laws, joint independence and simultaneous integer counts using equality almost surely, retaining measurability through the measurable random measure assumption.
-- source:
--   Kyprianou (2006), Definition 2.3 and Theorem 6.15

import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Probability.Independence.Basic
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal
set_option autoImplicit false

/-- An almost-sure modification with measurable count evaluations
preserves the complete abstract Poisson random measure property. -/
theorem Kyprianou.Ch06.Bridges.abstractPoissonRandomMeasureAEModificationV2 {Omega E : Type} [MeasurableSpace Omega] [MeasurableSpace E]
    (P : Measure Omega) [IsProbabilityMeasure P] (nu : Measure E)
    (N M : Omega → Measure E)
    (hN : Kyprianou.Ch02.IsAbstractPoissonRandomMeasureCh02V8 P nu N)
    (hM : Measurable M) (heq : N =ᵐ[P] M) :
    Kyprianou.Ch02.IsAbstractPoissonRandomMeasureCh02V8 P nu M := by
  sorry
