-- Prove2me | Theorems.hex_9c.hex_ac.Thm_GlobalTheory_QLog_StepGen_map_subst0
-- name    : GlobalTheory.QLog.StepGen.map_subst0
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T03:28:38.783734+00:00
-- url     : https://prove2.me/theorems/9cac8a2b-740f-5daf-a2c3-6268464c9f70
-- title:
--   Step Gen: map subst0
-- statement:
--   The Step Gen construction uses the map subst0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuasiLogarithmDevissageGenerationStep.lean#L18-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuasiLogarithmDevissageGenerationStep.lean#L18-L21

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_95.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupLawCoboundarySymmCocycleModStatement
import Definitions.hex_b7.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricCocycleModIdealEqCoboundaryQuasiLogStatement
import Definitions.hex_19.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedInOfQuasiLogarithmStatement
import Definitions.hex_2d.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFormalGroupLawLogWithLinearPartStatement
import Definitions.hex_55.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiLogarithmDevissageGenerationStep
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map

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

theorem GlobalTheory.QLog.StepGen.map_subst0 [Finite σ] (φ : R →+* S) {u : σ → MvPowerSeries τ R}
    (hu : ∀ i, constantCoeff (u i) = 0) (f : MvPowerSeries σ R) :
    map φ (subst u f) = subst (fun i => map φ (u i)) (map φ f) := by sorry
