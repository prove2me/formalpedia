-- Prove2me | Theorems.hex_8d.hex_82.Thm_GlobalTheory_ScalarNormBound_norm_le_one
-- name    : GlobalTheory.ScalarNormBound.norm_le_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T14:03:00.974946+00:00
-- url     : https://prove2.me/theorems/8d829366-a825-54fc-bc07-8e8fb6bdbe85
-- title:
--   Scalar Norm Bound: norm le one
-- statement:
--   The Scalar Norm Bound construction uses the norm le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormLeOne.lean#L34-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormLeOne.lean#L34-L43

import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_91.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_ClassFieldRamification_MinkAbs
import Definitions.hex_86.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_PlaceDict
import Definitions.hex_7f.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormLeOne
import Theorems.hex_b8.hex_1c.Thm_GlobalTheory_CoefEmbed_norm_le_one
import Theorems.hex_f8.hex_8f.Thm_GlobalTheory_Cyc_IsCyc_norm_le_one
import Theorems.hex_4e.hex_04.Thm_GlobalTheory_NonPowerRoot_norm_le_one
import Theorems.hex_73.hex_02.Thm_GlobalTheory_NormSum_Denom_norm_le_one
import Theorems.hex_62.hex_12.Thm_GlobalTheory_Proof_SemisimpleRepresentationIntegralConjugate_norm_le_one
import Theorems.hex_e2.hex_17.Thm_GlobalTheory_TiltAbs_norm_le_one
import Theorems.hex_99.hex_2a.Thm_GlobalTheory_UnramValue_norm_le_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.ScalarNormBound
variable {l : ℕ} [Fact (Nat.Prime l)]

theorem GlobalTheory.ScalarNormBound.norm_le_one : ∀ {l : ℕ} [inst : Fact (Nat.Prime l)] (c : UpperTheory.V.HV.Coef l) (x : ↥(UpperTheory.V.HV.Coef.O c)), ‖(↑x : PadicAlgCl l)‖ ≤ (1 : ℝ) := by sorry
