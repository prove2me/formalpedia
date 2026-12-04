-- Prove2me | Theorems.hex_c1.hex_c7.Thm_GlobalTheory_JSW_WhitModel_whit_mul
-- name    : GlobalTheory.JSW.WhitModel.whit_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T21:37:14.86929+00:00
-- url     : https://prove2.me/theorems/c1c737d3-88aa-58d1-a66a-c6106c8370ac
-- title:
--   Whit Model: whit mul
-- statement:
--   The Whit Model construction uses the whit mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NAInterSupSSubset.lean#L50-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NAInterSupSSubset.lean#L50-L54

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

theorem GlobalTheory.JSW.WhitModel.whit_mul {F : GA E a → ℂ} (hc : Continuous F) (hl : AutomorphicForm.IsLeftInvariant F) {u : GA E a}
    (hu : u ∈ NA E a) (g : GA E a) : whit F (u * g) = psiN u * whit F g := by sorry
