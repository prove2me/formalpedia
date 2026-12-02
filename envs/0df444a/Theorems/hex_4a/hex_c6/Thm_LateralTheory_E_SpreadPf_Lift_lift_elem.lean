-- Prove2me | Theorems.hex_4a.hex_c6.Thm_LateralTheory_E_SpreadPf_Lift_lift_elem
-- name    : LateralTheory.E.SpreadPf.Lift.lift_elem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T16:57:10.150784+00:00
-- url     : https://prove2.me/theorems/4ac65de1-874d-5ffd-8783-854b00c8b8f8
-- title:
--   Lift: lift elem
-- statement:
--   The Lift construction uses the lift elem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/EtaleSpreading/LiftPolys.lean#L10-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/EtaleSpreading/LiftPolys.lean#L10-L13

import Definitions.hex_fc.hex_6d.Def_Development_EtaleCohomology_EtaleSheaves_EtaleSpreading_EtSpreadsOf
import Definitions.hex_7a.hex_bd.Def_Development_EtaleCohomology_EtaleSheaves_EtaleSpreading_LiftPolys
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits
open LateralTheory LateralTheory.E LateralTheory.E.SpreadPf LateralTheory.E.SpreadPf.Lift
variable {J : Type} [SmallCategory J] [IsFiltered J] {D : J ⥤ CommRingCat.{0}} {c : Cocone D}

theorem LateralTheory.E.SpreadPf.Lift.lift_elem (hc : IsColimit c) (a : c.pt) : ∃ (j : J) (x : D.obj j), c.ι.app j x = a := by sorry
