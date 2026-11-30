-- Prove2me | Theorems.hex_80.hex_cb.Thm_LateralTheory_E_LeafKumSpecPf_sec_res_map
-- name    : LateralTheory.E.LeafKumSpecPf.sec_res_map
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:53:55.303129+00:00
-- url     : https://prove2.me/theorems/80cb7da5-b7ea-5ca5-9bf6-0525db5fcf85
-- title:
--   Leaf Kum Spec Pf: sec res map
-- statement:
--   The Leaf Kum Spec Pf construction uses the sec res map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafKumSpecPf.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafKumSpecPf.lean#L24-L26

import Definitions.hex_7c.hex_00.Def_Development_EtaleCohomology_EtaleSheaves_CupProductRingLaws
import Definitions.hex_ca.hex_db.Def_Development_EtaleCohomology_TateTwists_EtaleKummerClassSpecificationOfExistenceNaturali
import Definitions.hex_ed.hex_49.Def_Development_EtaleCohomology_EtaleSheaves_LeafKumSpecPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafKumSpecPf
variable {R : Type} [CommRing R]

theorem LateralTheory.E.LeafKumSpecPf.sec_res_map {F G : Shv R} (φ : F ⟶ G) {V U : Scheme.{0}} (g : V ⟶ U) (x : Sec F U) :
    Sec.res g (Sec.map φ x) = Sec.map φ (Sec.res g x) := by sorry
