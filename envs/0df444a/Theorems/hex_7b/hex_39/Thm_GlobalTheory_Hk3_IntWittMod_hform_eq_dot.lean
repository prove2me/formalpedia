-- Prove2me | Theorems.hex_7b.hex_39.Thm_GlobalTheory_Hk3_IntWittMod_hform_eq_dot
-- name    : GlobalTheory.Hk3.IntWittMod.hform_eq_dot
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T04:06:32.612579+00:00
-- url     : https://prove2.me/theorems/7b39ea9f-bf0d-5883-9423-ccd264224bb1
-- title:
--   Int Witt Mod: hform eq dot
-- statement:
--   The Int Witt Mod construction uses the hform eq dot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IntegralWittTheoremModUniformizerPow.lean#L37-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IntegralWittTheoremModUniformizerPow.lean#L37-L39

import Mathlib
import Definitions.hex_1e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SelfDualOne
import Definitions.hex_83.hex_93.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeModelVacuumTranslateClassesIndependent
import Definitions.hex_bb.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DvdPowZeroIff
import Definitions.hex_f9.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralWittUnitaryModUniformizerStatement
import Definitions.hex_5b.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitaryGroupHenselStepFamiliesStatement
import Definitions.hex_f3.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralWittTheoremModUniformizerPow
import Theorems.hex_d7.hex_8e.Thm_Formalism_DivisionValues_RationalHermitianForm_hform_eq_dot
import Theorems.hex_7f.hex_6c.Thm_Formalism_UG_P_hform_eq_dot

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Hk3 GlobalTheory.Hk3.IntWittMod
open Matrix GlobalTheory.Hk3.IntWitt
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]

theorem GlobalTheory.Hk3.IntWittMod.hform_eq_dot (σ : L →+* L) {n : ℕ} (J : Matrix (Fin n) (Fin n) L) (x y : Fin n → L) :
    Formalism.UG.hform σ J x y = (fun i => σ (x i)) ⬝ᵥ (J *ᵥ y) := by sorry
