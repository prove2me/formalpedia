-- Prove2me | Theorems.hex_d1.hex_83.Thm_GlobalTheory_AbLaw_LbSheafModel_isoOfGen_hom
-- name    : GlobalTheory.AbLaw.LbSheafModel.isoOfGen_hom
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:09:43.248341+00:00
-- url     : https://prove2.me/theorems/d1838d12-acf4-58b6-bbb9-eec8db179734
-- title:
--   Lb Sheaf Model: iso Of Gen hom
-- statement:
--   The Lb Sheaf Model construction uses the iso Of Gen hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AbelianSchemeLaws/NotExistsOfSubsingleton.lean#L50-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AbelianSchemeLaws/NotExistsOfSubsingleton.lean#L50-L52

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

theorem GlobalTheory.AbLaw.LbSheafModel.isoOfGen_hom {M M' : LB X} (hM : M.IsLB) (hM' : M'.IsLB) (w : LB.Gen (LB.div M' M))
    (hw : w.IsGen) :
    (lbSheaf.isoOfGen hM hM' w hw).hom = lbSheaf.secEquivHom hM hM' (DVR.genSec w hw) := by sorry
