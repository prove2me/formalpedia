-- Prove2me | Theorems.hex_89.hex_c2.Thm_LoeffenRenaud2010_Bridges_actual_affine_generator_mean_rate
-- name    : LoeffenRenaud2010.Bridges.actual_affine_generator_mean_rate
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T11:37:35.215135+00:00
-- url     : https://prove2.me/theorems/89c2dc63-2d15-5f7d-83cc-bc2c10e4209d
-- title:
--   The Lévy generator of an affine function is its slope times the mean rate
-- statement:
--   The compensated small-jump affine residual vanishes and the integrable large negative jumps contribute their signed mean.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_affine_generator_mean_rate {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hmean : LoeffenRenaud2010.finiteMean X.ν) (S K x : ℝ) :
    X.GeneratorIntegrable (fun z => S+K*z) x ∧
    X.generator (fun z => S+K*z) x = K*LoeffenRenaud2010.meanRate X := by
  sorry
