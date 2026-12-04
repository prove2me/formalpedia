-- Prove2me | Theorems.hex_d5.hex_06.Thm_GlobalTheory_JSW_WhitModel_diagPow_val
-- name    : GlobalTheory.JSW.WhitModel.diagPow_val
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T22:38:05.608295+00:00
-- url     : https://prove2.me/theorems/d5064aa9-47dc-52a3-a5e6-a70cec4c3f43
-- title:
--   Whit Model: diag Pow val
-- statement:
--   The Whit Model construction uses the diag Pow val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NAInterSupSSubset.lean#L83-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NAInterSupSSubset.lean#L83-L85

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

theorem GlobalTheory.JSW.WhitModel.diagPow_val {K : Type} [CommRing K] {n : ℕ} (ϖ : Kˣ) (l : Fin n → ℕ) :
    (diagPow ϖ l : Matrix (Fin n) (Fin n) K) = Matrix.diagonal fun i => (ϖ : K) ^ l i := by sorry
