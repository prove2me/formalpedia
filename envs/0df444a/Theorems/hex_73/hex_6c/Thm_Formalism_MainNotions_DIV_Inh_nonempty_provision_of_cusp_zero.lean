-- Prove2me | Theorems.hex_73.hex_6c.Thm_Formalism_MainNotions_DIV_Inh_nonempty_provision_of_cusp_zero
-- name    : Formalism.MainNotions.DIV.Inh.nonempty_provision_of_cusp_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:19:14.587987+00:00
-- url     : https://prove2.me/theorems/736c1fa6-b1eb-5b4a-bd69-9b7c375c9cee
-- title:
--   Inh: nonempty provision of cusp zero
-- statement:
--   The Inh construction uses the nonempty provision of cusp zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/WeightAlgebra.lean#L137-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/WeightAlgebra.lean#L137-L139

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

theorem Formalism.MainNotions.DIV.Inh.nonempty_provision_of_cusp_zero (D : D7) (B : WeightFamilies.Prov D) (P : ModuliIntegralCharts.Prov D) (hB : ∀ j, CuspZero B j)
    (hP : ∀ j, 1 ≤ j → j ≤ D.R.m → HasDat P j) : Nonempty (WeightAlgebra.Prov D B P) := by sorry
