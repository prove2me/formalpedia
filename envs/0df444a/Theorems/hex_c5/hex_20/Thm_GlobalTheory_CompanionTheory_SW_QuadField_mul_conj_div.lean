-- Prove2me | Theorems.hex_c5.hex_20.Thm_GlobalTheory_CompanionTheory_SW_QuadField_mul_conj_div
-- name    : GlobalTheory.CompanionTheory.SW.QuadField.mul_conj_div
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T16:22:54.565486+00:00
-- url     : https://prove2.me/theorems/c520c444-112a-5be4-8732-c183f7a62af3
-- title:
--   Quad Field: mul conj div
-- statement:
--   The Quad Field construction uses the mul conj div property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QuadraticBasisIntegralUnramified.lean#L87-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QuadraticBasisIntegralUnramified.lean#L87-L96

import Mathlib
import Definitions.hex_40.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsContent
import Definitions.hex_1b.hex_1a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorIntegerRingAlmostAllPlaces
import Definitions.hex_70.hex_8a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalRankOneDensityUniformizerPower
import Definitions.hex_f5.hex_36.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSquareMulOfNonsquareUnits
import Definitions.hex_82.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuadraticBasisIntegralUnramified
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypMass
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.QuadField
open GlobalTheory.CompanionTheory.SW.GoodRing
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  (w : Valuation K (WithZero (Multiplicative ℤ))) (B : Module.Basis (Fin 2) K A) {D : K}

theorem GlobalTheory.CompanionTheory.SW.QuadField.mul_conj_div (hBD : B 1 * B 1 = algebraMap K A D) (p q : K)
    (hN : p ^ 2 - D * q ^ 2 ≠ 0) :
    (algebraMap K A p + algebraMap K A q * B 1) *
      (algebraMap K A (p / (p ^ 2 - D * q ^ 2)) +
        algebraMap K A (-q / (p ^ 2 - D * q ^ 2)) * B 1) = 1 := by sorry
