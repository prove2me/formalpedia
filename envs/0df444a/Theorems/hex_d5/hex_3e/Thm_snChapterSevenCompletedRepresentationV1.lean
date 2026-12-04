-- Prove2me | Theorems.hex_d5.hex_3e.Thm_snChapterSevenCompletedRepresentationV1
-- name    : snChapterSevenCompletedRepresentationV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T13:05:39.793134+00:00
-- url     : https://prove2.me/theorems/d53e0669-64f0-5052-b3c2-2eecc879a47d
-- title:
--   Completed spectrally negative representation for Chapter 7
-- statement:
--   On the completed original probability space a spectrally negative Lévy law has the existing spectrally negative representative, indistinguishable from the original process and matching the supplied real Laplace exponent on its nonnegative domain.
-- source:
--   Kyprianou (2006), Chapter 7, Exercise 7.3

import Theorems.hex_d9.hex_d7.Thm_Kyprianou_Ch06_Bridges_spectrallyNegativeSourceToAvram
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic
open MeasureTheory Filter Set ProbabilityTheory Kyprianou.Ch06 AvramDividend.Classical
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem snChapterSevenCompletedRepresentationV1
    {Omega : Type} [mOmega : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ) (b : ℝ) (sigma2 : NNReal) (nu : Measure ℝ)
    (psi : ℝ → ℝ) (hX : IsRealLevyProcess P X)
    (hTriplet : IsLevyKhintchineTriplet P X b sigma2 nu)
    (hnegOpen : nu (Ioi (0 : ℝ)) = 0)
    (hLaplace : ∀ q : ℝ, 0 ≤ q →
      (∫ w, Real.exp (q * X 1 w) ∂P) = Real.exp (psi q)) :
    ∃ F : Filtration NNReal (inferInstance : MeasurableSpace (NullMeasurableSpace Omega P)),
    ∃ L : SpectrallyNegativeLevy P.completion F,
      (∀ᵐ w ∂P.completion, ∀ t, L.X t w = X t w) ∧
      (∀ q : ℝ, 0 ≤ q → L.ψ q = psi q) := by sorry
