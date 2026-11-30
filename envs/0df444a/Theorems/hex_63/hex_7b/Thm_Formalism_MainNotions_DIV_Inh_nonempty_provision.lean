-- Prove2me | Theorems.hex_63.hex_7b.Thm_Formalism_MainNotions_DIV_Inh_nonempty_provision
-- name    : Formalism.MainNotions.DIV.Inh.nonempty_provision
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:50:58.971858+00:00
-- url     : https://prove2.me/theorems/637bd22a-cb00-5449-b80f-6b526f052d7b
-- title:
--   Inh: nonempty provision
-- statement:
--   The Inh construction uses the nonempty provision property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/WeightAlgebra.lean#L141-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/WeightAlgebra.lean#L141-L146

import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_66.hex_1c.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_WeightFamilies
import Definitions.hex_65.hex_54.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_WeightAlgebra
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
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions

theorem Formalism.MainNotions.DIV.Inh.nonempty_provision (D : D7) (hO : OsRingOfIntegers D) (h66 : HasFullLocalData D) :
    ∃ (B : WeightFamilies.Prov D) (P : ModuliIntegralCharts.Prov D), Nonempty (WeightAlgebra.Prov D B P) := by sorry
