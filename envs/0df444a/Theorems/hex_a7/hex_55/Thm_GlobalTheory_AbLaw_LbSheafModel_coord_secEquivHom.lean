-- Prove2me | Theorems.hex_a7.hex_55.Thm_GlobalTheory_AbLaw_LbSheafModel_coord_secEquivHom
-- name    : GlobalTheory.AbLaw.LbSheafModel.coord_secEquivHom
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:09:37.508152+00:00
-- url     : https://prove2.me/theorems/a755466e-7833-5d7b-8f8e-8965b43f9a9c
-- title:
--   Lb Sheaf Model: coord sec Equiv Hom
-- statement:
--   The Lb Sheaf Model construction uses the coord sec Equiv Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AbelianSchemeLaws/NotExistsOfSubsingleton.lean#L43-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AbelianSchemeLaws/NotExistsOfSubsingleton.lean#L43-L48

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

theorem GlobalTheory.AbLaw.LbSheafModel.coord_secEquivHom {M M' : LB X} (hM : M.IsLB) (hM' : M'.IsLB) (w : LB.Sec (LB.div M' M))
    {V O : X.Opens} (s : SecOn M V) (p : M'.ι) (q : M.ι) (hp : O ≤ V ⊓ M'.U p)
    (hq : O ≤ V ⊓ M.U q) (h : O ≤ M'.U p ⊓ M.U q) :
    rs X hp (coord ((lbSheaf.secEquivHom hM hM' w).app V s) p) =
      rs X h (w.f (p, q)) * rs X hq (coord s q) := by sorry
