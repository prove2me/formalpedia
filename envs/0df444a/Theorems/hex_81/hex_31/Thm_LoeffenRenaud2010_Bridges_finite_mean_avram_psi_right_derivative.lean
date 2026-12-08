-- Prove2me | Theorems.hex_81.hex_31.Thm_LoeffenRenaud2010_Bridges_finite_mean_avram_psi_right_derivative
-- name    : LoeffenRenaud2010.Bridges.finite_mean_avram_psi_right_derivative
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T07:50:56.633292+00:00
-- url     : https://prove2.me/theorems/8131e86b-34c8-5563-8387-8696273d8225
-- title:
--   The original finite-mean Lévy exponent has right derivative equal to the mean rate
-- statement:
--   Use dominated convergence with the quadratic compensated small-jump bound and the first moment of jumps of magnitude at least one, in the exact Avram and Loeffen–Renaud cutoff convention.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Filter Set AvramDividend.Classical
open scoped Topology ENNReal NNReal
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.finite_mean_avram_psi_right_derivative {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hmean : LoeffenRenaud2010.finiteMean X.ν) :
    HasDerivWithinAt X.ψ (LoeffenRenaud2010.meanRate X) (Ici 0) 0 := by
  sorry
