-- Prove2me | Theorems.hex_9f.hex_bd.Thm_Formalism_MainNotions_ColumnSystems_ExtendedOrderBound_toOrderBoundDigits
-- name    : Formalism.MainNotions.ColumnSystems.ExtendedOrderBound.toOrderBoundDigits
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:02:40.366268+00:00
-- url     : https://prove2.me/theorems/9fbdffeb-fcd2-5039-9011-1be3b24a743a
-- title:
--   Extended Order Bound: to Order Bound Digits
-- statement:
--   The Extended Order Bound construction uses the to Order Bound Digits property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSystems.lean#L485-L487
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSystems.lean#L485-L487

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b4.hex_40.Def_Formalism_SharpRestriction_GrowthBounds_ObjSeg
import Definitions.hex_42.hex_c2.Def_Formalism_SharpRestriction_GrowthBounds_ObjBridge
import Definitions.hex_a4.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_CovariantDegrees
import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_25.hex_d9.Def_Formalism_SharpRestriction_GrowthBounds_ConclusionA2
import Definitions.hex_85.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSystems
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems
open Formalism.MainNotions.G

theorem Formalism.MainNotions.ColumnSystems.ExtendedOrderBound.toOrderBoundDigits {D : Formalism.BasicNotions.D7} {C0 CYb Cde Ck CD Cb CE1 CE2 Ct Cc : ℝ}
    (h : ExtendedOrderBound D C0 CYb Cde Ck CD Cb CE1 CE2 Ct Cc) : OrderBoundDigits D C0 CYb Cde Ck CD Cb CE1 CE2 Ct Cc := by sorry
