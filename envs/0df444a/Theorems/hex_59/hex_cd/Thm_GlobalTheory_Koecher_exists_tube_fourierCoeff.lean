-- Prove2me | Theorems.hex_59.hex_cd.Thm_GlobalTheory_Koecher_exists_tube_fourierCoeff
-- name    : GlobalTheory.Koecher.exists_tube_fourierCoeff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-24T17:49:43.370876+00:00
-- url     : https://prove2.me/theorems/59cdf8e4-8a2d-4462-ba5b-e0fb6ca543aa
-- title:
--   Koecher: exists tube fourier Coeff
-- statement:
--   The Koecher construction uses the exists tube fourier Coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/NormLeTsumOfCubeFourierCoeffLe.lean#L113-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/NormLeTsumOfCubeFourierCoeffLe.lean#L113-L184

import Mathlib
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_2b.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_GenMain
import Definitions.hex_5d.hex_32.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_FourierCoeffUnitCubeTranslateOfEntirePeriodic
import Definitions.hex_90.hex_17.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_SetIntegralPowEqZeroOfPosFreqEuclidean
import Definitions.hex_ad.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SndFDerivAddSndFDerivIEqZeroOfHarmonicAtLine
import Definitions.hex_63.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsNatMulQuadraticLt
import Definitions.hex_04.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_NormLeTsumOfCubeFourierCoeffLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex Matrix Filter Topology MeasureTheory
open scoped BigOperators Real
open GlobalTheory
open GlobalTheory.Koecher

theorem GlobalTheory.Koecher.exists_tube_fourierCoeff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℂ) → ℂ} {U : Set (ι → ℂ)} (hU : IsOpen U) (hU' : IsPreconnected U)
    (htube : ∀ z ∈ U, ∀ t : ι → ℝ, (fun i => (t i : ℂ)) + z ∈ U) (hf : DifferentiableOn ℂ f U)
    (hper : ∀ z ∈ U, ∀ i, f (z + Pi.single i 1) = f z) :
    ∃ a : (ι → ℤ) → ℝ, (∀ m, 0 ≤ a m) ∧
      (∀ z ∈ U, ∀ M : ℝ, (∀ t : ι → ℝ, ‖f ((fun i => (t i : ℂ)) + z)‖ ≤ M) →
        ∀ m, a m * Real.exp (-(2 * π * ∑ i, (m i : ℝ) * (z i).im)) ≤ M) ∧
      (∀ z ∈ U, ∀ b : (ι → ℤ) → ℝ, Summable b →
        (∀ m, a m * Real.exp (-(2 * π * ∑ i, (m i : ℝ) * (z i).im)) ≤ b m) →
          ‖f z‖ ≤ ∑' m, b m) := by sorry
