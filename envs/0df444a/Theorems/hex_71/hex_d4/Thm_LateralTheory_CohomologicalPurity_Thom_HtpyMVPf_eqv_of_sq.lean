-- Prove2me | Theorems.hex_71.hex_d4.Thm_LateralTheory_CohomologicalPurity_Thom_HtpyMVPf_eqv_of_sq
-- name    : LateralTheory.CohomologicalPurity.Thom.HtpyMVPf.eqv_of_sq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:42:38.102692+00:00
-- url     : https://prove2.me/theorems/71d4904a-c2a5-539b-a89e-50084187e581
-- title:
--   Htpy MVPf: eqv of sq
-- statement:
--   The Htpy MVPf construction uses the eqv of sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafHtpyMVPf.lean#L23-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafHtpyMVPf.lean#L23-L30

import Definitions.hex_a2.hex_8a.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHtpyPf
import Definitions.hex_e0.hex_a7.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHtpyMVPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom
open LateralTheory.CohomologicalPurity.Thom.HtpyMVPf

theorem LateralTheory.CohomologicalPurity.Thom.HtpyMVPf.eqv_of_sq (R : Type) [CommRing R] (F : Shv R) {A B A' B' : Spc} (f : A ⟶ B) (g : A' ⟶ B')
    (α : A ≅ A') (β : B ≅ B') (w : α.hom ≫ g = f ≫ β.hom) (hf : Eqv R f F) : Eqv R g F := by sorry
