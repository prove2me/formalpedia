-- Prove2me | Theorems.hex_72.hex_35.Thm_GlobalTheory_EX_szRow_sizeG_sizeWords
-- name    : GlobalTheory.EX.szRow_sizeG_sizeWords
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:57:20.393352+00:00
-- url     : https://prove2.me/theorems/723566bf-837e-5e6d-b00f-154ca862f08e
-- title:
--   EX: sz Row size G size Words
-- statement:
--   The EX construction uses the sz Row size G size Words property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SzRowSizeGSizeWords.lean#L54-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SzRowSizeGSizeWords.lean#L54-L55

import Mathlib
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_6d.hex_77.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LogAddRpowMulLogPowLeRpow
import Definitions.hex_d5.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowAndImp
import Definitions.hex_9e.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowCardWordsLe
import Definitions.hex_f7.hex_72.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowSizeGSizeWords
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.LevelStarExponents Formalism.MainNotions Formalism.MainNotions.Inhab GlobalTheory.EX NumberField
open GlobalTheory GlobalTheory.EX

theorem GlobalTheory.EX.szRow_sizeG_sizeWords : SzRow (fun _ _ L => SizeG L ∧ SizeWords L) := by sorry
