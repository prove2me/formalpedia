-- Prove2me | Theorems.hex_73.hex_92.Thm_LevyStochCalc_Brownian_Ito_condExp_sq_increment_of_martingale
-- name    : LevyStochCalc.Brownian.Ito.condExp_sq_increment_of_martingale
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-20T18:02:28.431158+00:00
-- url     : https://prove2.me/theorems/73928662-5fb2-4115-a16c-16403c08c000
-- title:
--   condExp sq increment of martingale
-- statement:
--   The source theorem `LevyStochCalc.Brownian.Ito.condExp_sq_increment_of_martingale` is extracted from `LevyStochCalc.Brownian.ItoL2CompletionConvergence`. The original Lean proposition is retained verbatim, and its proof is tracked separately for remote certification.
-- source:
--   https://github.com/cgarryZA/LevyStochCalc

import Definitions.hex_b3.hex_ce.Def_LevyStochCalc_Brownian_ItoL2CompletionConvergence_F001

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# Brownian Itô integral: `L¹`/`L²` convergence and adapted approximation

Transfer of the martingale property along `L¹`-limits, criteria for `L¹`
convergence of squares from `L²` bounds, the endpoint `L²` bound for differences of
simple integrals, and the existence of an adapted `SimplePredictable` integrand
within a prescribed `L²([0, T] × Ω)` tolerance of a progressively measurable
square-integrable integrand, together with the norm and increment identities they
use.
-/

namespace LevyStochCalc.Brownian.Ito

open MeasureTheory
open scoped NNReal ENNReal

universe u
variable {Ω : Type u} [MeasurableSpace Ω]

theorem _root_.LevyStochCalc.Brownian.Ito.condExp_sq_increment_of_martingale
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
    {ℱ : MeasureTheory.Filtration ℝ ‹MeasurableSpace Ω›}
    {M : ℝ → Ω → ℝ}
    (hmart : MeasureTheory.Martingale M ℱ P)
    {s t : ℝ} (hMs : MeasureTheory.MemLp (M s) 2 P) (hMt : MeasureTheory.MemLp (M t) 2 P)
    (hst : s ≤ t) :
    P[(fun ω => (M t ω - M s ω) ^ 2) | ℱ s]
      =ᵐ[P] fun ω => (P[(fun ω => (M t ω) ^ 2) | ℱ s]) ω - (M s ω) ^ 2 := by sorry
