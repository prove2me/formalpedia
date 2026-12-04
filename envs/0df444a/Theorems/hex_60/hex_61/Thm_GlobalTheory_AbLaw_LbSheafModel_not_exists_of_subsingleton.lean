-- Prove2me | Theorems.hex_60.hex_61.Thm_GlobalTheory_AbLaw_LbSheafModel_not_exists_of_subsingleton
-- name    : GlobalTheory.AbLaw.LbSheafModel.not_exists_of_subsingleton
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:29:04.777089+00:00
-- url     : https://prove2.me/theorems/6061d306-e6e6-5cda-9831-8293dfe7b57e
-- title:
--   Lb Sheaf Model: not exists of subsingleton
-- statement:
--   The Lb Sheaf Model construction uses the not exists of subsingleton property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AbelianSchemeLaws/NotExistsOfSubsingleton.lean#L18-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AbelianSchemeLaws/NotExistsOfSubsingleton.lean#L18-L27

import Mathlib
import Definitions.hex_e3.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_ExistsIsLocallyFreeDataUnique
import Definitions.hex_ea.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_NotExistsOfSubsingleton
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
noncomputable section
open GlobalTheory GlobalTheory.AbLaw GlobalTheory.AbLaw.LbSheafModel
open GlobalTheory.LB
variable {X X' : Scheme.{0}}

theorem GlobalTheory.AbLaw.LbSheafModel.not_exists_of_subsingleton [Nonempty X] (F : X.Modules) (hF : ∀ V, Subsingleton Γ(F, V)) :
    ¬ ∃ M : LB X, M.IsLB ∧ Nonempty (lbSheaf M ≅ F) := by sorry
