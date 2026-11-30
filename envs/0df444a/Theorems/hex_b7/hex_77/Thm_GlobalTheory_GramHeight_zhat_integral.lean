-- Prove2me | Theorems.hex_b7.hex_77.Thm_GlobalTheory_GramHeight_zhat_integral
-- name    : GlobalTheory.GramHeight.zhat_integral
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T14:14:46.32919+00:00
-- url     : https://prove2.me/theorems/b7773c82-e858-5423-8245-99209fa3fa23
-- title:
--   Gram Height: zhat integral
-- statement:
--   The Gram Height construction uses the zhat integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/EquivIntegral.lean#L92-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/EquivIntegral.lean#L92-L106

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
variable (D : D7)

theorem GlobalTheory.GramHeight.zhat_integral {T T' : D.host.E} (F0 : FlagG (VS D) D.R.rS T) (Λ : LatV D) (hΛ : IsRowLat D F0 Λ)
    (F' : LFlag (hS D) D.R.rS T') (hF : IsTermF D Λ (lf D F0) F') (a b : Fin (D.R.rS + 1)) :
    IsIntegral ℤ (ZhatL (lf D F0) F' a b) := by sorry
