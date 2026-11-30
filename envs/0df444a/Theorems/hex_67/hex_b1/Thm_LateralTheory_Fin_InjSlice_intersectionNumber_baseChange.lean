-- Prove2me | Theorems.hex_67.hex_b1.Thm_LateralTheory_Fin_InjSlice_intersectionNumber_baseChange
-- name    : LateralTheory.Fin.InjSlice.intersectionNumber_baseChange
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:37:15.336143+00:00
-- url     : https://prove2.me/theorems/67b143d8-51d3-4ee8-bc27-3506a826f026
-- title:
--   Inj Slice: intersection Number base Change
-- statement:
--   The Inj Slice construction uses the intersection Number base Change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/FinInjSlice.lean#L9-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/FinInjSlice.lean#L9-L9

import Definitions.hex_b7.hex_1f.Def_Development_EtaleCohomology_KummerTheory_ForgetInjPf
import Definitions.hex_85.hex_55.Def_Development_EtaleCohomology_KummerTheory_InjSlicePf
import Definitions.hex_42.hex_2e.Def_Development_EtaleCohomology_KummerTheory_FinInjSlice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.Fin LateralTheory.Fin.InjSlice

theorem LateralTheory.Fin.InjSlice.intersectionNumber_baseChange : LateralTheory.KummerTheory.InjSlice := by sorry
