-- Prove2me | Theorems.hex_4d.hex_b0.Thm_P2M_GlobalTheory_UJGrowth_uMat_inv_mul__c6222bae90ec
-- name    : P2M_GlobalTheory_UJGrowth_uMat_inv_mul__c6222bae90ec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:52:54.678765+00:00
-- url     : https://prove2.me/theorems/4db060c3-f15e-5605-a6ed-65b0927dd449
-- title:
--   P2 M Global Theory UJGrowth u Mat inv mul  c6222bae90ec: P2 M Global Theory UJGrowth u Mat inv mul  c6222bae90ec
-- statement:
--   The P2 M Global Theory UJGrowth u Mat inv mul  c6222bae90ec construction uses the P2 M Global Theory UJGrowth u Mat inv mul  c6222bae90ec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnitaryJHaarEntryBoundedPolynomialGrowth.lean#L30-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnitaryJHaarEntryBoundedPolynomialGrowth.lean#L30-L32

import Mathlib
import Definitions.hex_08.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_RealObj
import Definitions.hex_70.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentRadicalInterConjugateClosedUnimodular
import Definitions.hex_55.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsHaarMeasureOfSigmaFinite
import Definitions.hex_f3.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryJHaarEntryBoundedPolynomialGrowth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric
open scoped Matrix
open GlobalTheory GlobalTheory.UJGrowth
variable {n : ℕ} {ε : Fin n → Bool}

theorem P2M_GlobalTheory_UJGrowth_uMat_inv_mul__c6222bae90ec (g : Formalism.REAL.UJ ε) : Formalism.MainNotions.S.uMat g⁻¹ * Formalism.MainNotions.S.uMat g = 1 := by sorry

alias «GlobalTheory».«UJGrowth».«uMat_inv_mul'» := P2M_GlobalTheory_UJGrowth_uMat_inv_mul__c6222bae90ec
