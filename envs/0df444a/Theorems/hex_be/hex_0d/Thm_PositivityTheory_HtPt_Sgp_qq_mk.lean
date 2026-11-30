-- Prove2me | Theorems.hex_be.hex_0d.Thm_PositivityTheory_HtPt_Sgp_qq_mk
-- name    : PositivityTheory.HtPt.Sgp.qq_mk
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:36:25.262609+00:00
-- url     : https://prove2.me/theorems/be0df48a-8091-56d8-82d7-e98631b22a0e
-- title:
--   Sgp: qq mk
-- statement:
--   The Sgp construction uses the qq mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/ValCastSub.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/ValCastSub.lean#L22-L23

import Mathlib
import Definitions.hex_fb.hex_e5.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ValLeOfMem
import Definitions.hex_1d.hex_cc.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ExistsDualOf
import Definitions.hex_1e.hex_6e.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CompMemAddFun
import Definitions.hex_32.hex_38.Def_ReciprocityTheory_DualLattices_HasLenLeOfSurj
import Definitions.hex_ac.hex_90.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ValCastSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.GR GlobalTheory.CompanionTheory.Ar.Num.FamEx
open PositivityTheory.Xgn.TestGroupPoint
open scoped Matrix
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Sgp
variable {R : Type} [CommRing R]

theorem PositivityTheory.HtPt.Sgp.qq_mk (p g : ℕ) (u : Fin g → R) :
    qq p R g (Submodule.Quotient.mk u) = fun k => Ideal.Quotient.mk _ (u k) := by sorry
