-- Prove2me | Theorems.hex_8b.hex_c6.Thm_rogozinNontrivialBoundaryForcesPositiveHeightConstantV1
-- name    : rogozinNontrivialBoundaryForcesPositiveHeightConstantV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T21:57:29.650959+00:00
-- url     : https://prove2.me/theorems/8bc6de95-00b7-5e76-8ac7-768b9045b878
-- title:
--   A nonzero ladder Fourier boundary gives a positive height normalisation
-- statement:
--   If a real Lévy process has an actual killed bivariate inverse-ladder transform and its zero-time-discount height Fourier exponent is not identically zero, then the real part of its height Laplace exponent at parameter one is strictly positive.
-- source:
--   Kyprianou (2006), Chapter 7, Exercise 7.4 and Proposition 7.13

import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Theorems.hex_00.hex_a4.Thm_complexExponentialSemigroupParameterUniqueV1
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exp
import Theorems.hex_dc.hex_86.Thm_AvramDividend_Classical_positiveLIntegral_exp_neg_mul_Ioi
import Theorems.hex_55.hex_a2.Thm_noncompoundCharacteristicExponentNotZeroV1
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch06
open scoped ENNReal NNReal Topology
set_option autoImplicit false
open Classical

theorem rogozinNontrivialBoundaryForcesPositiveHeightConstantV1 {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal)
    (hX : IsRealLevyProcess P X)
    (k : ℂ → ℂ → ℂ)
    (hK : ∀ (a b : ℂ), 0 ≤ a.re → 0 ≤ b.re → ∀ r : NNReal,
      (∫ w, let t := inverseLocalTime L r w
        if t = ⊤ then 0 else Complex.exp (-(a*(↑((t.untopD 0:NNReal):ℝ):ℂ) +
          b*(↑(runningMaximum X (t.untopD 0) w):ℂ))) ∂P) =
        Complex.exp (-(↑(r:ℝ):ℂ)*k a b))
    (hNonzero : ∃ ξ : ℝ, k 0 (-(Complex.I*(ξ:ℂ))) ≠ 0) :
    0 < (k 0 1).re := by sorry
