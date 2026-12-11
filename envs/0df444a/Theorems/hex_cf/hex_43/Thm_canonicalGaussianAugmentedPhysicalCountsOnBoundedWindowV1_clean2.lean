-- Prove2me | Theorems.hex_cf.hex_43.Thm_canonicalGaussianAugmentedPhysicalCountsOnBoundedWindowV1_clean2
-- name    : canonicalGaussianAugmentedPhysicalCountsOnBoundedWindowV1_clean2
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-11T16:33:54.509453+00:00
-- url     : https://prove2.me/theorems/cf43bc65-ccba-5d32-be32-94f0db8e31d4
-- title:
--   canonicalGaussianAugmentedPhysicalCountsOnBoundedWindowV1_clean (clean re-publication, second generation)
-- statement:
--   For any drift, Gaussian variance parameter and Lévy measure, there is a Lévy process with the prescribed Lévy-Khintchine exponent whose intrinsic marked jump counts coincide almost surely and simultaneously with its Poisson driver on all Borel subsets of a fixed bounded positive-time separated mark window.
-- source:
--   Kyprianou (2006), Theorem 7.7 proof -- clean re-publication of canonicalGaussianAugmentedPhysicalCountsOnBoundedWindowV1 (original proof by WillR, submission 9738cc91-c357-43d6-b498-f7fb6fe383c9); the historical rows that carried the four false-as-typed children are not reproduced. -- second-generation clean re-publication of canonicalGaussianAugmentedPhysicalCountsOnBoundedWindowV1_clean (original proof by WillR, submission 9738cc91-c357-43d6-b498-f7fb6fe383c9); the historical rows that carried the false-as-typed children are not reproduced.

import Theorems.hex_b6.hex_12.Thm_Kyprianou_Ch02_levyCoordinateAEMeasurableV1
import Theorems.hex_f8.hex_59.Thm_Kyprianou_Ch01_iIndepFun_paired_independent_processes
import Mathlib.MeasureTheory.Measure.Prod
import Theorems.hex_d8.hex_ad.Thm_Kyprianou_Ch02_normalisedBrownianDriverExistsV1
import Theorems.hex_37.hex_d6.Thm_Kyprianou_Ch02_gaussianDriftIndependentIncrementsV1
import Theorems.hex_7d.hex_92.Thm_Kyprianou_Ch02_sourceFaithfulGaussianDriftStationaryIncrementsV1
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.FiniteMeasureExt
import Theorems.hex_45.hex_43.Thm_canonicalPureJumpPhysicalCountsOnBoundedWindowV1_clean2
import Theorems.hex_a9.hex_7f.Thm_Kyprianou_Ch02_poissonRandomMeasureProductSndV1
import Theorems.hex_00.hex_45.Thm_intrinsicJumpMeasureAddContinuousPathV1
import Theorems.hex_fd.hex_0c.Thm_Kyprianou_Ch02_indepFunSeparateProductCoordinatesV1
open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch04 LevyStochCalc.Poisson
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem canonicalGaussianAugmentedPhysicalCountsOnBoundedWindowV1_clean2
    (b : ℝ) (σ : NNReal) (ν : Measure ℝ) (hν : IsLevyMeasure ν) [SigmaFinite ν] (T : NNReal) :
    ∃ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∃ (P : Measure Ω) (hP : IsProbabilityMeasure P),
        letI : IsProbabilityMeasure P := hP
        ∃ (N : PoissonRandomMeasure.{0,0,0} P ν) (Z : NNReal → Ω → ℝ),
          IsLevyProcess Z P ∧
          (∀ t : NNReal, ∀ ξ : ℝ, charFun (P.map (Z t)) ξ =
            Complex.exp (((t : ℝ) : ℂ) * Kyprianou.Ch01.levyTripleExponent ⟨b,σ^2,ν,hν⟩ ξ)) ∧
          ∀ᵐ w ∂P, ∀ B : Set ℝ, MeasurableSet B →
            (∃ a : ℝ, 0 < a ∧ B ⊆ {x : ℝ | a < |x|}) →
            ∀ C : Set (ℝ × ℝ), MeasurableSet C →
              C ⊆ Ioc (0 : ℝ) (T : ℝ) ×ˢ B →
              pathJumpMeasure Z (fun t v => Function.leftLim (fun u => Z u v) t) w C = N.N w C := by sorry
