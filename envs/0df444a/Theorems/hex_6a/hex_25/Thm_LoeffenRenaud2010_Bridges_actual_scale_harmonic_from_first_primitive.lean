-- Prove2me | Theorems.hex_6a.hex_25.Thm_LoeffenRenaud2010_Bridges_actual_scale_harmonic_from_first_primitive
-- name    : LoeffenRenaud2010.Bridges.actual_scale_harmonic_from_first_primitive
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T12:29:19.171274+00:00
-- url     : https://prove2.me/theorems/6a25d641-30ef-5a86-aff8-e5ce84c05938
-- title:
--   The original scale function is harmonic from the first primitive residual
-- statement:
--   Differentiate the exact residual, using right derivatives without diffusion and the classical two-sided derivative with diffusion.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

open MeasureTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_scale_harmonic_from_first_primitive {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hX : ¬ X.HasMonotonePaths) (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hm : LoeffenRenaud2010.finiteMean X.ν) (hC : ContDiffOn ℝ 1 W (Ioi 0))
    (hLip : LoeffenRenaud2010.LocallyLipschitzDerivative W)
    (hi : ∀ t > 0, X.GeneratorIntegrable (LoeffenRenaud2010.integratedScale W) t)
    (hRes : ∀ t > 0, X.generator (LoeffenRenaud2010.integratedScale W) t-
      q*LoeffenRenaud2010.integratedScale W t=1) :
    ∀ x > 0, X.generator W x-q*W x=0 := by
  sorry
