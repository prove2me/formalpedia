-- Prove2me | Theorems.hex_76.hex_4d.Thm_LateralTheory_CohomologicalPurity_Thom_HtpyOnePf_eqv_of_sq
-- name    : LateralTheory.CohomologicalPurity.Thom.HtpyOnePf.eqv_of_sq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:44:08.948845+00:00
-- url     : https://prove2.me/theorems/764d5a6d-ba0d-5380-87fe-74b5733c814a
-- title:
--   Htpy One Pf: eqv of sq
-- statement:
--   The Htpy One Pf construction uses the eqv of sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafHtpyOnePf.lean#L16-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafHtpyOnePf.lean#L16-L23

import Definitions.hex_a2.hex_8a.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHtpyPf
import Definitions.hex_3d.hex_aa.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHtpyOnePf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC Polynomial
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom
open LateralTheory.CohomologicalPurity.Thom.HtpyOnePf

theorem LateralTheory.CohomologicalPurity.Thom.HtpyOnePf.eqv_of_sq {R : Type} [CommRing R] (F : Shv R) {E1 E2 E3 E4 : Spc} (f : E1 ⟶ E2) (g : E3 ⟶ E4)
    (a : E3 ⟶ E1) (b : E4 ⟶ E2) [IsIso a] [IsIso b] (w : a ≫ f = g ≫ b) (hg : Eqv R g F) : Eqv R f F := by sorry
