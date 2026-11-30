-- Prove2me | Theorems.hex_b0.hex_4a.Thm_Formalism_MainNotions_DIV_Inh_nonempty_entries_of_partition
-- name    : Formalism.MainNotions.DIV.Inh.nonempty_entries_of_partition
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:23:38.036208+00:00
-- url     : https://prove2.me/theorems/b04a0577-2065-42f6-8734-4a77d30ea113
-- title:
--   Inh: nonempty entries of partition
-- statement:
--   The Inh construction uses the nonempty entries of partition property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/OrbitPlaces.lean#L53-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/OrbitPlaces.lean#L53-L78

import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_27.hex_e9.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_OrbitPlaces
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
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.OrbitPlaces

theorem Formalism.MainNotions.DIV.Inh.nonempty_entries_of_partition (D : D7) (h : NuIsPart D) : Nonempty (Ent D) := by sorry
