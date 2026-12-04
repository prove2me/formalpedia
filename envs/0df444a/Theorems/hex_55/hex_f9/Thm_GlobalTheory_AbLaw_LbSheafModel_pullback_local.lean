-- Prove2me | Theorems.hex_55.hex_f9.Thm_GlobalTheory_AbLaw_LbSheafModel_pullback_local
-- name    : GlobalTheory.AbLaw.LbSheafModel.pullback_local
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:10:01.691153+00:00
-- url     : https://prove2.me/theorems/55f93542-2f5e-5ba1-9065-4e0bd80b0377
-- title:
--   Lb Sheaf Model: pullback local
-- statement:
--   The Lb Sheaf Model construction uses the pullback local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AbelianSchemeLaws/NotExistsOfSubsingleton.lean#L116-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AbelianSchemeLaws/NotExistsOfSubsingleton.lean#L116-L120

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

theorem GlobalTheory.AbLaw.LbSheafModel.pullback_local {M : LB X} (hM : M.IsLB) (R : Type) [CommRing R] [IsLocalRing R]
    (π : Spec (CommRingCat.of R) ⟶ X) :
    Nonempty ((Scheme.Modules.pullback π).obj (lbSheaf M) ≅ unitMod _) := by sorry
