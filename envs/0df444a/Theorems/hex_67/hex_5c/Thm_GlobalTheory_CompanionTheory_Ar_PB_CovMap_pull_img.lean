-- Prove2me | Theorems.hex_67.hex_5c.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_pull_img
-- name    : GlobalTheory.CompanionTheory.Ar.PB.CovMap.pull_img
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T11:41:08.729518+00:00
-- url     : https://prove2.me/theorems/675c73ad-290a-5daa-9279-cc8ef4533f81
-- title:
--   Cov Map: pull img
-- statement:
--   The Cov Map construction uses the pull img property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/IsMultiHomogIdealMap.lean#L169-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/IsMultiHomogIdealMap.lean#L169-L193

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_ff.hex_77.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SameOrbitRefl
import Definitions.hex_15.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsImg
import Definitions.hex_a5.hex_16.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelBaseProjectionPointsStatement
import Definitions.hex_9b.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsMultiHomogOfPullWeight
import Definitions.hex_4a.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PtsOverPt
import Definitions.hex_1e.hex_08.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticFirstStatement
import Definitions.hex_ad.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticSecondStatement
import Definitions.hex_db.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticThirdStatement
import Definitions.hex_f5.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogResolutionMapLocallyAnalyticStatement
import Definitions.hex_31.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogResolutionCompatiblePullbackStatement
import Definitions.hex_56.hex_37.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticFourthStatement
import Definitions.hex_3b.hex_02.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticFifthStatement
import Definitions.hex_85.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticSixthStatement
import Definitions.hex_ae.hex_65.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticSeventhStatement
import Definitions.hex_6c.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticEighthStatement
import Definitions.hex_91.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticNinthStatement
import Definitions.hex_8d.hex_15.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsMultiHomogIdealMap
import Theorems.hex_ed.hex_f2.Thm_GroundTheory_Automorphic_IsCongr_map
import Theorems.hex_e0.hex_84.Thm_GroundTheory_Automorphic_IsHermitianFor_map
import Theorems.hex_0c.hex_1c.Thm_GroundTheory_Automorphic_SqNorm_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.CovMap
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
  {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ} {M : FlagModel y Ψ N j} {K' : Type} [Fintype K']
  {ι' : K' → Type} [∀ k, Fintype (ι' k)] {Φ' : Type} [Field Φ'] {y' : (Σ k, ι' k) → Φ'}
  {M' : FlagModel y' Ψ N j}

theorem GlobalTheory.CompanionTheory.Ar.PB.CovMap.pull_img (Cv : FlagCover M' M) {d : ℕ} (hP : IsArithVar (mCoordIdeal y) (d + 2))
    (hP' : IsArithVar (mCoordIdeal y') (d + 2)) (G : MRing ι) (a : K → ℕ) (hG : IsMultiHomog G a)
    (hn : G ∉ mCoordIdeal y) :
    ∃ (g : MRing ι') (a' : K' → ℕ), IsMultiHomog g a' ∧ g ∉ mCoordIdeal y' ∧
      ∀ z ∈ mcPts (mCoordIdeal y'), ∀ w ∈ mcPts (mCoordIdeal y), IsImg Cv z w →
        eval w (map (Int.castRingHom ℂ) G) = 0 → eval z (map (Int.castRingHom ℂ) g) = 0 := by sorry
