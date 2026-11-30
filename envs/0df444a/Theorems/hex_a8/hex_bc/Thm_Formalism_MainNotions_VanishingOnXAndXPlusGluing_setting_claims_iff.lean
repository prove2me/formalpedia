-- Prove2me | Theorems.hex_a8.hex_bc.Thm_Formalism_MainNotions_VanishingOnXAndXPlusGluing_setting_claims_iff
-- name    : Formalism.MainNotions.VanishingOnXAndXPlusGluing.setting_claims_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T13:02:23.596696+00:00
-- url     : https://prove2.me/theorems/a8bcaa1c-309e-5fa9-bc87-7fd301b7b175
-- title:
--   Vanishing On XAnd XPlus Gluing: setting claims iff
-- statement:
--   The Vanishing On XAnd XPlus Gluing construction uses the setting claims iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/GluingLemmasAndTheorems.lean#L61-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/GluingLemmasAndTheorems.lean#L61-L71

import Mathlib
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_85.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsPrimitiveSub
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_cd.hex_88.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GluingLemmasAndTheorems
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.VanishingOnXAndXPlusGluing
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.MainNotions.VanishingOnXAndXPlusGluing.setting_claims_iff (D : D7) : DefiniteComplementAndPairRank D ↔ GlobalIntegralModelCondition D ∧ HyperplaneRank D ∧ DefiniteRankOne D := by sorry
