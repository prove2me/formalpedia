-- Prove2me | Theorems.hex_9b.hex_e3.Thm_P2M_GlobalTheory_GramHeight_one_le_prod__98ba5751be98
-- name    : P2M_GlobalTheory_GramHeight_one_le_prod__98ba5751be98
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:14:33.774195+00:00
-- url     : https://prove2.me/theorems/9be394ee-b942-5d0b-ab9f-470eec2342a4
-- title:
--   P2 M Global Theory Gram Height one le prod  98ba5751be98: P2 M Global Theory Gram Height one le prod  98ba5751be98
-- statement:
--   The P2 M Global Theory Gram Height one le prod  98ba5751be98 construction uses the P2 M Global Theory Gram Height one le prod  98ba5751be98 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/EquivIntegral.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/EquivIntegral.lean#L20-L21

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

theorem P2M_GlobalTheory_GramHeight_one_le_prod__98ba5751be98 {ι : Type} (s : Finset ι) (x : ι → ℝ) (h : ∀ i ∈ s, 1 ≤ x i) : 1 ≤ ∏ i ∈ s, x i := by sorry

alias «GlobalTheory».«GramHeight».«one_le_prod'» := P2M_GlobalTheory_GramHeight_one_le_prod__98ba5751be98
