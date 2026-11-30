-- Prove2me | Theorems.hex_5f.hex_93.Thm_LateralTheory_CohomologicalPurity_Thom_HtpyOnePf_pull_bij_of_iso
-- name    : LateralTheory.CohomologicalPurity.Thom.HtpyOnePf.pull_bij_of_iso
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:44:07.680824+00:00
-- url     : https://prove2.me/theorems/5f93dec7-d89e-5c21-91df-b1de88617e44
-- title:
--   Htpy One Pf: pull bij of iso
-- statement:
--   The Htpy One Pf construction uses the pull bij of iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafHtpyOnePf.lean#L10-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafHtpyOnePf.lean#L10-L14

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

theorem LateralTheory.CohomologicalPurity.Thom.HtpyOnePf.pull_bij_of_iso {R : Type} [CommRing R] (F : Shv R) {E E' : Spc} (a : E ⟶ E') [IsIso a] (n : ℤ) :
    Function.Bijective (pull R a F n) := by sorry
