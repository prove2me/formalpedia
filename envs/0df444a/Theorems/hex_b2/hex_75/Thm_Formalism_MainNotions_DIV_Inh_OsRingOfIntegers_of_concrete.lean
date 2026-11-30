-- Prove2me | Theorems.hex_b2.hex_75.Thm_Formalism_MainNotions_DIV_Inh_OsRingOfIntegers_of_concrete
-- name    : Formalism.MainNotions.DIV.Inh.OsRingOfIntegers_of_concrete
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:49:32.228406+00:00
-- url     : https://prove2.me/theorems/b275238c-4db5-5229-b3bb-e9111981c7d3
-- title:
--   Inh: Os Ring Of Integers of concrete
-- statement:
--   The Inh construction uses the Os Ring Of Integers of concrete property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/WeightFamilies.lean#L20-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/WeightFamilies.lean#L20-L53

import Definitions.hex_27.hex_26.Def_Formalism_SharpRestriction_Divisibility_WeightFamilies
import Definitions.hex_66.hex_1c.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_WeightFamilies
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Inh
open Formalism.BasicNotions NumberField

theorem Formalism.MainNotions.DIV.Inh.OsRingOfIntegers_of_concrete (D : D7) (h : OsConcrete D) : OsRingOfIntegers D := by sorry
