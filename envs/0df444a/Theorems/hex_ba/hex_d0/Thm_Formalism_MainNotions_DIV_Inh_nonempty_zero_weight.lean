-- Prove2me | Theorems.hex_ba.hex_d0.Thm_Formalism_MainNotions_DIV_Inh_nonempty_zero_weight
-- name    : Formalism.MainNotions.DIV.Inh.nonempty_zero_weight
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:50:20.633161+00:00
-- url     : https://prove2.me/theorems/bad0a8d2-ecde-59d3-91a7-383c2024fb8c
-- title:
--   Inh: nonempty zero weight
-- statement:
--   The Inh construction uses the nonempty zero weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/WeightFamilies.lean#L9-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/WeightFamilies.lean#L9-L11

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

theorem Formalism.MainNotions.DIV.Inh.nonempty_zero_weight (D : D7) (j : ℕ) : Nonempty (Formalism.MainNotions.WeightFamilies.Wt D j) := by sorry
