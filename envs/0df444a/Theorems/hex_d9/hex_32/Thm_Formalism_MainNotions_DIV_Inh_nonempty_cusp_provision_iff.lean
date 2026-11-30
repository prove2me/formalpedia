-- Prove2me | Theorems.hex_d9.hex_32.Thm_Formalism_MainNotions_DIV_Inh_nonempty_cusp_provision_iff
-- name    : Formalism.MainNotions.DIV.Inh.nonempty_cusp_provision_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:56:36.308182+00:00
-- url     : https://prove2.me/theorems/d9327bf8-a28e-42be-9dcc-0631868cbf35
-- title:
--   Inh: nonempty cusp provision iff
-- statement:
--   The Inh construction uses the nonempty cusp provision iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/WeightFamilies.lean#L85-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/WeightFamilies.lean#L85-L86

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

theorem Formalism.MainNotions.DIV.Inh.nonempty_cusp_provision_iff (D : D7) : Nonempty (Formalism.MainNotions.WeightFamilies.Prov D) ↔ OsRingOfIntegers D := by sorry
