-- Prove2me | Theorems.hex_ab.hex_93.Thm_P2M_LateralTheory_E_SpreadPf_Lift_map___map_c91be8b70ef0
-- name    : P2M_LateralTheory_E_SpreadPf_Lift_map___map_c91be8b70ef0
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T16:57:10.273126+00:00
-- url     : https://prove2.me/theorems/ab93b8a2-c894-55c1-b96d-b7b4e4756be0
-- title:
--   P2 M Lateral Theory E Spread Pf Lift map   map c91be8b70ef0: P2 M Lateral Theory E Spread Pf Lift map   map c91be8b70ef0
-- statement:
--   The P2 M Lateral Theory E Spread Pf Lift map   map c91be8b70ef0 construction uses the P2 M Lateral Theory E Spread Pf Lift map   map c91be8b70ef0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/EtaleSpreading/LiftPolys.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/EtaleSpreading/LiftPolys.lean#L15-L17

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

theorem P2M_LateralTheory_E_SpreadPf_Lift_map___map_c91be8b70ef0 {σ : Type} {j k : J} (u : j ⟶ k) (q : MvPolynomial σ (D.obj j)) :
    MvPolynomial.map (c.ι.app k).hom (MvPolynomial.map (D.map u).hom q) = MvPolynomial.map (c.ι.app j).hom q := by sorry

alias «LateralTheory».«E».«SpreadPf».«Lift».«map_ι_map» := P2M_LateralTheory_E_SpreadPf_Lift_map___map_c91be8b70ef0
