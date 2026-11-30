-- Prove2me | Theorems.hex_53.hex_7d.Thm_P2M_GlobalTheory_Sieg_EisQ_ee_int_mul__8e2b560be624
-- name    : P2M_GlobalTheory_Sieg_EisQ_ee_int_mul__8e2b560be624
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:53:02.931279+00:00
-- url     : https://prove2.me/theorems/537d39da-1893-55ff-9867-4a9ebdef4f28
-- title:
--   P2 M Global Theory Sieg Eis Q ee int mul  8e2b560be624: P2 M Global Theory Sieg Eis Q ee int mul  8e2b560be624
-- statement:
--   The P2 M Global Theory Sieg Eis Q ee int mul  8e2b560be624 construction uses the P2 M Global Theory Sieg Eis Q ee int mul  8e2b560be624 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HasQExpansionSmoothedEisensteinFxWeightOne.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HasQExpansionSmoothedEisensteinFxWeightOne.lean#L15-L16

import Mathlib
import Definitions.hex_23.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Integral
import Definitions.hex_70.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CthFac
import Definitions.hex_39.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MultipliableAndSgNeZero
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_44.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasQExpansionOfLevelLinearOperations
import Definitions.hex_27.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasQExpansionSmoothedEisensteinFxWeightOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped UpperHalfPlane
open GlobalTheory.Sieg GlobalTheory.QFam GlobalTheory.KummerEisensteinGalois
open GlobalTheory GlobalTheory.Sieg GlobalTheory.Sieg.EisQ

theorem P2M_GlobalTheory_Sieg_EisQ_ee_int_mul__8e2b560be624 (n : ℤ) (z : ℂ) : ee (n * z) = ee z ^ n := by sorry

alias «GlobalTheory».«Sieg».«EisQ».«ee_int_mul'» := P2M_GlobalTheory_Sieg_EisQ_ee_int_mul__8e2b560be624
