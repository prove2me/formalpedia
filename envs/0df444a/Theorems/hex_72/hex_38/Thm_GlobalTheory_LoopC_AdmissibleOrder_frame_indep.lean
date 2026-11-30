-- Prove2me | Theorems.hex_72.hex_38.Thm_GlobalTheory_LoopC_AdmissibleOrder_frame_indep
-- name    : GlobalTheory.LoopC.AdmissibleOrder.frame_indep
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:35:00.476589+00:00
-- url     : https://prove2.me/theorems/72386d42-932d-5926-9717-f5bfe21ead10
-- title:
--   Admissible Order: frame indep
-- statement:
--   The Admissible Order construction uses the frame indep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NormPowLeCardFlagQuotient.lean#L47-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NormPowLeCardFlagQuotient.lean#L47-L75

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_a5.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsPartnerLift
import Definitions.hex_5e.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormPowLeCardFlagQuotient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open scoped Classical
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.AdmissibleOrder
open GlobalTheory.LoopC.Partner
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}

theorem GlobalTheory.LoopC.AdmissibleOrder.frame_indep (F : FlagG S r T) (F' : FlagG S r T') (hG : Gflag F F' ≠ 0) (b : Fin (r + 1) → E)
    (hb : ∑ j, b j • F'.fvec j = 0) : b = 0 := by sorry
