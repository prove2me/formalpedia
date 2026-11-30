-- Prove2me | Theorems.hex_a5.hex_87.Thm_LateralTheory_E_LeafTwResHtpyPf_res_isKInj
-- name    : LateralTheory.E.LeafTwResHtpyPf.res_isKInj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:50:44.145765+00:00
-- url     : https://prove2.me/theorems/a5877b2c-bbfe-5e88-b6c8-42c35b06328d
-- title:
--   Leaf Tw Res Htpy Pf: res is KInj
-- statement:
--   The Leaf Tw Res Htpy Pf construction uses the res is KInj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTwResHtpyPf.lean#L8-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTwResHtpyPf.lean#L8-L10

import Definitions.hex_61.hex_f6.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwPairHtpyPf
import Definitions.hex_7c.hex_b7.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwResHtpyPf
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
open LateralTheory LateralTheory.E LateralTheory.E.LeafTwResHtpyPf

theorem LateralTheory.E.LeafTwResHtpyPf.res_isKInj (R : Type) [CommRing R] (F : Shv R) : (res R F).IsKInjective := by sorry
