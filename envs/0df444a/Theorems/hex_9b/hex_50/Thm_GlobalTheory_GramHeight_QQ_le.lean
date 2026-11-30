-- Prove2me | Theorems.hex_9b.hex_50.Thm_GlobalTheory_GramHeight_QQ_le
-- name    : GlobalTheory.GramHeight.QQ_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T14:15:02.004218+00:00
-- url     : https://prove2.me/theorems/9b5094c1-3d29-5254-bcac-5c5e8ae00002
-- title:
--   Gram Height: QQ le
-- statement:
--   The Gram Height construction uses the QQ le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/EquivIntegral.lean#L152-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/EquivIntegral.lean#L152-L185

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_fa.hex_2e.Def_Formalism_FlagUnipotentLattices_CardSubgroupsOfIndexLe
import Definitions.hex_58.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniquePlace
import Definitions.hex_29.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsZEquivGramBoundedMinorsStatement
import Definitions.hex_54.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EquivIntegral
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE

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
variable (D : D7)

theorem GlobalTheory.GramHeight.QQ_le (Z : GramM D) {b C Y : ℝ} (hH : 1 ≤ b ^ (C * (D.R.m : ℝ) ^ 2))
    (hY : D.host.rdE ^ (2 * (D.R.rS + 1) ^ 2) ≤ Y) :
    QQ D Z ≤ (Y * b ^ (C * (D.R.m : ℝ) ^ 2)) ^ ((D.R.rS + 1) * D.R.f) * sizeZ D b C Z := by sorry
