-- Prove2me | Theorems.hex_c5.hex_48.Thm_GlobalTheory_CompanionTheory_SW_SplitIdeals_exists_br
-- name    : GlobalTheory.CompanionTheory.SW.SplitIdeals.exists_br
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T16:23:59.911844+00:00
-- url     : https://prove2.me/theorems/c548faa8-f481-5ac0-8b7f-8cbf8f8aa5ac
-- title:
--   Split Ideals: exists br
-- statement:
--   The Split Ideals construction uses the exists br property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QuadraticBasisIntegralOrder.lean#L71-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QuadraticBasisIntegralOrder.lean#L71-L74

import Mathlib
import Definitions.hex_40.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsContent
import Definitions.hex_1b.hex_1a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorIntegerRingAlmostAllPlaces
import Definitions.hex_70.hex_8a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalRankOneDensityUniformizerPower
import Definitions.hex_f5.hex_36.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSquareMulOfNonsquareUnits
import Definitions.hex_3f.hex_95.Def_GroundTheory_GlobalFields_LocalFieldAtPlace
import Definitions.hex_1e.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuadraticBasisIntegralOrder
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.SplitIdeals
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]

theorem GlobalTheory.CompanionTheory.SW.SplitIdeals.exists_br (B : Module.Basis (Fin 2) K A) (hB0 : B 0 = 1) (e : K) (h2 : (2 : K) ≠ 0)
    (he : e ≠ 0) (y : A) : ∃ a b : K, y = br (B 1) e a b ∧
      a = B.repr y 0 + B.repr y 1 * e ∧ b = B.repr y 0 - B.repr y 1 * e := by sorry
