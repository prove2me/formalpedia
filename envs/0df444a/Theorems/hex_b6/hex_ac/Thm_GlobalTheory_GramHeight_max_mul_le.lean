-- Prove2me | Theorems.hex_b6.hex_ac.Thm_GlobalTheory_GramHeight_max_mul_le
-- name    : GlobalTheory.GramHeight.max_mul_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:15:00.533545+00:00
-- url     : https://prove2.me/theorems/b6acd7db-5774-5b0b-a1f4-8c3a7ce44e43
-- title:
--   Gram Height: max mul le
-- statement:
--   The Gram Height construction uses the max mul le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/EquivIntegral.lean#L14-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/EquivIntegral.lean#L14-L18

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_fa.hex_2e.Def_Formalism_FlagUnipotentLattices_CardSubgroupsOfIndexLe
import Definitions.hex_58.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniquePlace
import Definitions.hex_29.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsZEquivGramBoundedMinorsStatement
import Definitions.hex_54.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EquivIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GramHeight

theorem GlobalTheory.GramHeight.max_mul_le {c y : ℝ} (hc : 1 ≤ c) : max 1 (c * y) ≤ c * max 1 y := by sorry
