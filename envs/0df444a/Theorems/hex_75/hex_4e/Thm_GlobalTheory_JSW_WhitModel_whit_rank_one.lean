-- Prove2me | Theorems.hex_75.hex_4e.Thm_GlobalTheory_JSW_WhitModel_whit_rank_one
-- name    : GlobalTheory.JSW.WhitModel.whit_rank_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:05:01.371467+00:00
-- url     : https://prove2.me/theorems/754e865e-14d9-5dc9-81ed-a84a29f98e0a
-- title:
--   Whit Model: whit rank one
-- statement:
--   The Whit Model construction uses the whit rank one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NAInterSupSSubset.lean#L56-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NAInterSupSSubset.lean#L56-L57

import Mathlib
import Definitions.hex_b7.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRapidInf
import Definitions.hex_31.hex_4c.Def_GroundTheory_AutomorphicForms_MultiplicityOne_Equivariance
import Definitions.hex_bb.hex_42.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharLocal
import Definitions.hex_bf.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NAInterSupSSubset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.WhitModel
open GlobalTheory.CuspRep GroundTheory.Automorphic GroundTheory.Automorphic.FourierWhittaker
variable {E : Type} [Field E] [NumberField E] {a : ℕ}

theorem GlobalTheory.JSW.WhitModel.whit_rank_one {F : GA E 1 → ℂ} (hc : Continuous F) (g : GA E 1) : whit F g = F g := by sorry
