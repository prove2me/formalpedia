-- Prove2me | Theorems.hex_d2.hex_79.Thm_GlobalTheory_QLog_StepGen_mvPowerSeriesMap_evalTwoGroups
-- name    : GlobalTheory.QLog.StepGen.mvPowerSeriesMap_evalTwoGroups
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T03:28:48.953204+00:00
-- url     : https://prove2.me/theorems/d279457b-cc2c-557f-87ab-ff45650c7bea
-- title:
--   Step Gen: mv Power Series Map eval Two Groups
-- statement:
--   The Step Gen construction uses the mv Power Series Map eval Two Groups property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuasiLogarithmDevissageGenerationStep.lean#L35-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuasiLogarithmDevissageGenerationStep.lean#L35-L43

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_95.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupLawCoboundarySymmCocycleModStatement
import Definitions.hex_b7.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricCocycleModIdealEqCoboundaryQuasiLogStatement
import Definitions.hex_19.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedInOfQuasiLogarithmStatement
import Definitions.hex_2d.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFormalGroupLawLogWithLinearPartStatement
import Definitions.hex_55.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiLogarithmDevissageGenerationStep
import Theorems.hex_b8.hex_59.Thm_GlobalTheory_CobEdges_mvPowerSeriesMap_evalTwoGroups
import Theorems.hex_a8.hex_61.Thm_GlobalTheory_CobSymCoc_mvPowerSeriesMap_evalTwoGroups
import Theorems.hex_c3.hex_d0.Thm_GlobalTheory_CocLift_mvPowerSeriesMap_evalTwoGroups
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_b9.hex_6d.Thm_GlobalTheory_LawUp_mvPowerSeriesMap_evalTwoGroups
import Theorems.hex_09.hex_ca.Thm_GlobalTheory_QLog_LogLin_mvPowerSeriesMap_evalTwoGroups

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open GlobalTheory GlobalTheory.QLog GlobalTheory.QLog.StepGen
variable {R S : Type} [CommRing R] [CommRing S] {d : ℕ} {σ τ : Type}

theorem GlobalTheory.QLog.StepGen.mvPowerSeriesMap_evalTwoGroups (φ : R →+* S) {u v : Fin d → MvPowerSeries τ R}
    (hu : ∀ i, constantCoeff (u i) = 0) (hv : ∀ i, constantCoeff (v i) = 0)
    (c : MvPowerSeries (Fin d ⊕ Fin d) R) :
    map φ (at2 c u v) = at2 (map φ c) (fun i => map φ (u i)) (fun i => map φ (v i)) := by sorry
