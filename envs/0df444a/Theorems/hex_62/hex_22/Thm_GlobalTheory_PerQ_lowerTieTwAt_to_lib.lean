-- Prove2me | Theorems.hex_62.hex_22.Thm_GlobalTheory_PerQ_lowerTieTwAt_to_lib
-- name    : GlobalTheory.PerQ.lowerTieTwAt_to_lib
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T20:58:44.298002+00:00
-- url     : https://prove2.me/theorems/62225361-9819-54d4-bfc7-4fee70077901
-- title:
--   Per Q: lower Tie Tw At to lib
-- statement:
--   The Per Q construction uses the lower Tie Tw At to lib property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LowerTwistedCompatibleOfEvaluationBranching.lean#L9-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LowerTwistedCompatibleOfEvaluationBranching.lean#L9-L12

import Mathlib
import Definitions.hex_3a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LowerTieTwAt
import Definitions.hex_60.hex_35.Def_Formalism_LocalToGlobal_GroupLattices_AdmissibleAtGeneratorPlaces
import Definitions.hex_c1.hex_80.Def_Formalism_SharpRestriction_Divisibility_HookProducts_AdmPtTw
import Definitions.hex_a7.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LowerTwistedCompatibleOfEvaluationBranching
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Forms
open GlobalTheory GlobalTheory.PerQ

theorem GlobalTheory.PerQ.lowerTieTwAt_to_lib : ∀ (D : D7) (T : TwForms D) (u : D.what₂.Word) (μ : D.what₂.Tup),
    GlobalTheory.PerQ.LowerTieTwAt D T u μ → Formalism.MainNotions.DIV.HookProducts.AdmPtTw.LowerTieTwAt D T u μ := by sorry
