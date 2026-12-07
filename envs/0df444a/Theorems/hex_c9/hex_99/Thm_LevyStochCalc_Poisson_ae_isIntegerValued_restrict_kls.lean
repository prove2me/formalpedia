-- Prove2me | Theorems.hex_c9.hex_99.Thm_LevyStochCalc_Poisson_ae_isIntegerValued_restrict_kls
-- name    : LevyStochCalc.Poisson.ae_isIntegerValued_restrict_kls
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-07T07:25:34.330737+00:00
-- url     : https://prove2.me/theorems/c99946cc-e83b-5a4d-b632-ca66856e9b4b
-- title:
--   ae isIntegerValued restrict (KLS side)
-- statement:
--   Let N be a Poisson random measure (KLSModular definition) on a probability space with mark intensity nu, and let R be a measurable set of time-mark space of finite reference intensity. Then almost surely, the restriction of the random measure N(omega) to R is integer-valued: every measurable set has a natural-number mass under (N(omega)).restrict R. This is the KLS-side native re-proof of LevyStochCalc.Poisson.ae_isIntegerValued_restrict (F000), whose statement is identical except that N is the KLS Poisson random measure; the F000 version cannot be applied here because the two definitions declare the Poisson random measure structure under the same name.
-- source:
--   Ch10 Build 10 Phase 1 step N1 (SCOPE section 2 Part (1)): the F000 theorem 84711406-69f9-4c80-a139-e1ca6622c5e3, statement verbatim with N resolving to the KLS structure; pi-system infrastructure from the N0 mirror Def 029b76f9-c758-5cee-8626-7b895ca30ca5.

import Definitions.hex_02.hex_9b.Def_Kyprianou_Ch10_LevyStochCalc_Poisson_Atomic_KLS
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# Atomicity of a Poisson random measure on a finite-activity window (KLS side)

A Poisson random measure carries a natural mass on each measurable set of finite intensity, one
set at a time and only almost surely. Over a window of finite intensity the counts on a countable
generating pi-system are simultaneously natural on a single event of full measure, and the sets of
natural mass form a Dynkin system, so on that event the restricted measure is integer-valued. On
a countably separated mark space it is then a finite sum of Dirac masses.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace LevyStochCalc.Poisson

universe u v

variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]

section CountablyGenerated

variable [MeasurableSpace.CountablyGenerated E]

theorem _root_.LevyStochCalc.Poisson.ae_isIntegerValued_restrict_kls (N : PoissonRandomMeasure P ν) {R : Set (ℝ × E)}
    (hRm : MeasurableSet R) (hRfin : referenceIntensity ν R ≠ ⊤) :
    ∀ᵐ ω ∂P, Probability.IsIntegerValued ((N.N ω).restrict R) := by sorry
