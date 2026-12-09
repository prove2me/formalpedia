-- Prove2me | Theorems.hex_d7.hex_66.Thm_Formalism_MainNotions_TestSideCounting_stmtE_of_OpNS
-- name    : Formalism.MainNotions.TestSideCounting.stmtE_of_OpNS
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T05:44:53.401377+00:00
-- url     : https://prove2.me/theorems/d7661053-f166-587b-81f7-ec6aec519753
-- title:
--   Test Side Counting: stmt E of Op NS
-- statement:
--   The Test Side Counting construction uses the stmt E of Op NS property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear.lean#L14-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear.lean#L14-L22

import Definitions.hex_48.hex_b1.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_Closed
import Definitions.hex_44.hex_00.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_ScaleZeroIff
import Definitions.hex_97.hex_ad.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_LogSizeBoundLe
import Definitions.hex_bf.hex_0c.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_OnePosDef
import Definitions.hex_4b.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_FirstWeightLeConductor
import Definitions.hex_9b.hex_21.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_RestXiPOfNS
import Definitions.hex_1d.hex_45.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.Pf14

theorem Formalism.MainNotions.TestSideCounting.stmtE_of_OpNS (D : Formalism.BasicNotions.D7)
    (h : ∀ CLa Ck Crk Cdeg : ℝ, RestTSOp D CLa Ck Crk Cdeg ∧ RestNS D CLa Ck Crk Cdeg 26 2 24 60) : tableLineDegreeFive.ClosedFormOfAdmitted D := by sorry
