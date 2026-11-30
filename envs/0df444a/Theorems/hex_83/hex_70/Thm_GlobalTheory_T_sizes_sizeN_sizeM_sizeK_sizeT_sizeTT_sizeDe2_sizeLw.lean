-- Prove2me | Theorems.hex_83.hex_70.Thm_GlobalTheory_T_sizes_sizeN_sizeM_sizeK_sizeT_sizeTT_sizeDe2_sizeLw
-- name    : GlobalTheory.T.sizes_sizeN_sizeM_sizeK_sizeT_sizeTT_sizeDe2_sizeLw
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:49:52.082303+00:00
-- url     : https://prove2.me/theorems/83706a79-28e7-5f94-8448-1103846c2434
-- title:
--   T: sizes size N size M size K size T size TT size De2 size Lw
-- statement:
--   The T construction uses the sizes size N size M size K size T size TT size De2 size Lw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SzRowRankSizesStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SzRowRankSizesStatement.lean#L7-L8

import Mathlib
import Definitions.hex_3b.hex_95.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowRankSizes
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_c1.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowRankSizesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.LevelStarExponents Formalism.MainNotions Formalism.MainNotions.Inhab GlobalTheory.EX NumberField
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.sizes_sizeN_sizeM_sizeK_sizeT_sizeTT_sizeDe2_sizeLw : SzRow (fun _ _ L => SizeN L ∧ SizeM L ∧ SizeK L ∧ SizeT L ∧ SizeTT L ∧ SizeDe2 L ∧ SizeLw L) := by sorry
