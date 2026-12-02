-- Prove2me | Theorems.hex_b6.hex_0f.Thm_LateralTheory_E_SpreadPf_Lift_lift_poly
-- name    : LateralTheory.E.SpreadPf.Lift.lift_poly
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T16:57:11.476604+00:00
-- url     : https://prove2.me/theorems/b60fb1c7-5045-59f0-8ed7-75918c8efe0a
-- title:
--   Lift: lift poly
-- statement:
--   The Lift construction uses the lift poly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/EtaleSpreading/LiftPolys.lean#L19-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/EtaleSpreading/LiftPolys.lean#L19-L33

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

theorem LateralTheory.E.SpreadPf.Lift.lift_poly (hc : IsColimit c) {σ : Type} (p : MvPolynomial σ c.pt) :
    ∃ (j : J) (q : MvPolynomial σ (D.obj j)), MvPolynomial.map (c.ι.app j).hom q = p := by sorry
