-- Prove2me | Theorems.hex_c3.hex_29.Thm_LateralTheory_CohomologicalPurity_DictPf_res_pair
-- name    : LateralTheory.CohomologicalPurity.DictPf.res_pair
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:43:50.483737+00:00
-- url     : https://prove2.me/theorems/c3291d37-c8a4-5e34-9104-be04ef0ba6c6
-- title:
--   Dict Pf: res pair
-- statement:
--   The Dict Pf construction uses the res pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafDictPf.lean#L61-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafDictPf.lean#L61-L65

import Definitions.hex_a6.hex_fe.Def_Development_EtaleCohomology_CohomologicalPurity_LeafClCut
import Definitions.hex_ac.hex_10.Def_Development_EtaleCohomology_KummerTheory_FlasquePf
import Definitions.hex_30.hex_de.Def_Development_EtaleCohomology_CohomologicalPurity_LeafDictPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.DictPf

theorem LateralTheory.CohomologicalPurity.DictPf.res_pair {R : Type} [CommRing R] (hE : LeafEv) {G : Shv R} {X : Scheme.{0}} {U : X.Opens}
    (m : (free R).obj (Qp U) ⟶ G) :
    Sec.res U.ι (ev ((free R).map (pushout.inl _ _) ≫ m)) = Sec.res U.ι (ev ((free R).map (pushout.inr _ _) ≫ m)) := by sorry
