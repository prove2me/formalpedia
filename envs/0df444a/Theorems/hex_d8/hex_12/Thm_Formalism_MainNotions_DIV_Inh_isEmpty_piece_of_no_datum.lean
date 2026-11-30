-- Prove2me | Theorems.hex_d8.hex_12.Thm_Formalism_MainNotions_DIV_Inh_isEmpty_piece_of_no_datum
-- name    : Formalism.MainNotions.DIV.Inh.isEmpty_piece_of_no_datum
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:50:28.400229+00:00
-- url     : https://prove2.me/theorems/d81221b4-12e4-5638-89e0-5e5f5e70727e
-- title:
--   Inh: is Empty piece of no datum
-- statement:
--   The Inh construction uses the is Empty piece of no datum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/WeightAlgebra.lean#L58-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/WeightAlgebra.lean#L58-L59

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

theorem Formalism.MainNotions.DIV.Inh.isEmpty_piece_of_no_datum (D : D7) (B : WeightFamilies.Prov D) (P : ModuliIntegralCharts.Prov D) (j : ℕ) (h : IsEmpty P.Dat) :
    IsEmpty (WeightAlgebra.PJ D B P j) := by sorry
