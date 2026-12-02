-- Prove2me | Theorems.hex_d3.hex_8a.Thm_LateralTheory_E_SpreadPf_Lift_lift_polys
-- name    : LateralTheory.E.SpreadPf.Lift.lift_polys
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T16:57:07.416863+00:00
-- url     : https://prove2.me/theorems/d38ae201-62e8-5068-8119-b14b68ab2500
-- title:
--   Lift: lift polys
-- statement:
--   The Lift construction uses the lift polys property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/EtaleSpreading/LiftPolys.lean#L35-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/EtaleSpreading/LiftPolys.lean#L35-L46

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

theorem LateralTheory.E.SpreadPf.Lift.lift_polys (hc : IsColimit c) {σ : Type} : ∀ (m : ℕ) (p : Fin m → MvPolynomial σ c.pt),
    ∃ (j : J) (q : Fin m → MvPolynomial σ (D.obj j)), ∀ i, MvPolynomial.map (c.ι.app j).hom (q i) = p i
  := by sorry
