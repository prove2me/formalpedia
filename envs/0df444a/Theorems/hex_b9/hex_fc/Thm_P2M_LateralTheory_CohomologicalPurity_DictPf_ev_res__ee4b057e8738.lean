-- Prove2me | Theorems.hex_b9.hex_fc.Thm_P2M_LateralTheory_CohomologicalPurity_DictPf_ev_res__ee4b057e8738
-- name    : P2M_LateralTheory_CohomologicalPurity_DictPf_ev_res__ee4b057e8738
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:50:08.124969+00:00
-- url     : https://prove2.me/theorems/b9fcb069-78d5-5438-8dca-6383ca305b5e
-- title:
--   P2 M Lateral Theory Cohomological Purity Dict Pf ev res  ee4b057e8738: P2 M Lateral Theory Cohomological Purity Dict Pf ev res  ee4b057e8738
-- statement:
--   The P2 M Lateral Theory Cohomological Purity Dict Pf ev res  ee4b057e8738 construction uses the P2 M Lateral Theory Cohomological Purity Dict Pf ev res  ee4b057e8738 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafEvPf.lean#L11-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafEvPf.lean#L11-L18

import Definitions.hex_30.hex_de.Def_Development_EtaleCohomology_CohomologicalPurity_LeafDictPf
import Definitions.hex_fb.hex_52.Def_Development_EtaleCohomology_CohomologicalPurity_LeafEvPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.KummerTheory.FlasquePf
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.DictPf
variable {R : Type} [CommRing R] {G : Shv R} {X : Scheme.{0}}

theorem P2M_LateralTheory_CohomologicalPurity_DictPf_ev_res__ee4b057e8738 (m : (free R).obj (yoneda.obj X) ⟶ G) {V : Scheme.{0}} (h : V ⟶ X) :
    (m.hom.app (op V)).hom (freeGen R (yoneda.obj X) V h) = Sec.res h (ev m) := by sorry

alias «LateralTheory».«CohomologicalPurity».«DictPf».«ev_res'» := P2M_LateralTheory_CohomologicalPurity_DictPf_ev_res__ee4b057e8738
