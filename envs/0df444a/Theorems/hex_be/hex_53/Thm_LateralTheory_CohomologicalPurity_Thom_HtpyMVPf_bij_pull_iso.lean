-- Prove2me | Theorems.hex_be.hex_53.Thm_LateralTheory_CohomologicalPurity_Thom_HtpyMVPf_bij_pull_iso
-- name    : LateralTheory.CohomologicalPurity.Thom.HtpyMVPf.bij_pull_iso
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:42:38.45752+00:00
-- url     : https://prove2.me/theorems/be534493-1ca5-5f6a-88ff-0348d73e1e96
-- title:
--   Htpy MVPf: bij pull iso
-- statement:
--   The Htpy MVPf construction uses the bij pull iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafHtpyMVPf.lean#L14-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafHtpyMVPf.lean#L14-L21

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

theorem LateralTheory.CohomologicalPurity.Thom.HtpyMVPf.bij_pull_iso (R : Type) [CommRing R] (F : Shv R) {A B : Spc} (e : A ≅ B) (n : ℤ) :
    Function.Bijective (pull R e.hom F n) := by sorry
