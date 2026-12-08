-- Prove2me | Theorems.hex_97.hex_d6.Thm_LoeffenRenaud2010_Bridges_actual_finite_mean_integrable_and_unbounded_standing
-- name    : LoeffenRenaud2010.Bridges.actual_finite_mean_integrable_and_unbounded_standing
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T11:50:16.911713+00:00
-- url     : https://prove2.me/theorems/97d61cbd-a374-5e1e-9b05-c0c43e4a1aa7
-- title:
--   Finite Lévy mean makes the unit increment integrable
-- statement:
--   Combine the finite right exponent derivative with the actual one-unit moment formula and infer the standing conditions in the unbounded-variation case.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Analysis.Calculus.Deriv.Slope

open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_finite_mean_integrable_and_unbounded_standing {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hmean : LoeffenRenaud2010.finiteMean X.ν) :
    Integrable (X.X 1) P ∧
      (¬ X.HasMonotonePaths → ¬ X.BoundedVariation → X.Standing) := by
  sorry
