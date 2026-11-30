-- Prove2me | Theorems.hex_b9.hex_da.Thm_GlobalTheory_T_sizes_sizeW_sizeBm_sizeXpp
-- name    : GlobalTheory.T.sizes_sizeW_sizeBm_sizeXpp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:49:52.427303+00:00
-- url     : https://prove2.me/theorems/b9da5b18-3beb-581f-bf91-7ff6267662ab
-- title:
--   T: sizes size W size Bm size Xpp
-- statement:
--   The T construction uses the sizes size W size Bm size Xpp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SzRowSizeWSizeBmSizeXppStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SzRowSizeWSizeBmSizeXppStatement.lean#L7-L8

import Mathlib
import Definitions.hex_38.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowSizeWSizeBmSizeXpp
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_e9.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowSizeWSizeBmSizeXppStatement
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

theorem GlobalTheory.T.sizes_sizeW_sizeBm_sizeXpp : SzRow (fun _ _ L => SizeW L ∧ SizeBm L ∧ SizeXpp L) := by sorry
