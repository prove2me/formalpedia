-- Prove2me | Theorems.hex_7c.hex_60.Thm_RefractedLevy2010_Bridges_truncatedJumpExponentDrift
-- name    : RefractedLevy2010.Bridges.truncatedJumpExponentDrift
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T15:29:56.720108+00:00
-- url     : https://prove2.me/theorems/7c60f2b8-6055-53a8-99e9-dbd697ecedd9
-- title:
--   Exact finite cutoff exponent including the compensating drift
-- statement:
--   Exact finite cutoff exponent including the compensating drift.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure

open MeasureTheory Set Filter AvramDividend.Classical ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section

theorem RefractedLevy2010.Bridges.truncatedJumpExponentDrift (ν : Measure ℝ) (hν : IsLevyMeasure ν) (c r θ : ℝ)
    (hr : 0<r) (hr₁ : r≤1) (hθ : 0≤θ) :
    let B := Iic (-r)
    let S := Ioo (-1:ℝ) 0 ∩ {z : ℝ | r ≤ |z|}
    let ρ := ν.restrict B
    (∫ y in Ioo (-1:ℝ) 0,y ∂ρ)=(∫ y in S,y ∂ν) ∧
    laplaceExponent c 0 ρ θ =
      (c-(∫ y in S,y ∂ν))*θ+(∫ y in B,Real.exp (θ*y)-1 ∂ν)  := by sorry
