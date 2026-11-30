-- Prove2me | Theorems.hex_7c.hex_f5.Thm_LateralTheory_E_LeafOneSpecPf_res_neg_zero
-- name    : LateralTheory.E.LeafOneSpecPf.res_neg_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:30:28.976825+00:00
-- url     : https://prove2.me/theorems/7cf5266f-2d09-422f-82f2-8a5a80838ee8
-- title:
--   Leaf One Spec Pf: res neg zero
-- statement:
--   The Leaf One Spec Pf construction uses the res neg zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafOneSpecPf.lean#L11-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafOneSpecPf.lean#L11-L17

import Definitions.hex_7c.hex_00.Def_Development_EtaleCohomology_EtaleSheaves_CupProductRingLaws
import Definitions.hex_e5.hex_0c.Def_Development_EtaleCohomology_TateTwists_EtaleCochainEvaluationNaturalInRestriction
import Definitions.hex_16.hex_23.Def_Development_EtaleCohomology_EtaleSheaves_LeafOneSpecPf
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
open LateralTheory LateralTheory.E LateralTheory.E.LeafOneSpecPf
open LateralTheory.E.CupProductRingLaws

theorem LateralTheory.E.LeafOneSpecPf.res_neg_zero (R : Type) [CommRing R] (F : Shv R) (n : ℤ) (hn : n < 0) : IsZero ((res R F).X n) := by sorry
