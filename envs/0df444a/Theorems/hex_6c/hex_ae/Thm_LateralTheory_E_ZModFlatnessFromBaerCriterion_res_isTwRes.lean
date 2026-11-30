-- Prove2me | Theorems.hex_6c.hex_ae.Thm_LateralTheory_E_ZModFlatnessFromBaerCriterion_res_isTwRes
-- name    : LateralTheory.E.ZModFlatnessFromBaerCriterion.res_isTwRes
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:44:56.653861+00:00
-- url     : https://prove2.me/theorems/6cae54be-d3c3-4876-91db-3da2d55fb2c8
-- title:
--   ZMod Flatness From Baer Criterion: res is Tw Res
-- statement:
--   The ZMod Flatness From Baer Criterion construction uses the res is Tw Res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/TwistTensorRestriction.lean#L31-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/TwistTensorRestriction.lean#L31-L37

import Definitions.hex_61.hex_f6.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwPairHtpyPf
import Definitions.hex_fc.hex_fd.Def_Development_EtaleCohomology_EtaleSheaves_TwistTensorRestriction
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
open LateralTheory LateralTheory.E LateralTheory.E.ZModFlatnessFromBaerCriterion

theorem LateralTheory.E.ZModFlatnessFromBaerCriterion.res_isTwRes (q : ℕ) [NeZero q] (i : ℤ) :
    IsTwRes q i (res (ZMod q) (tw q i)) (fun _ ζ => resGen i ζ) := by sorry
