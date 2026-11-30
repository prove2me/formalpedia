-- Prove2me | Theorems.hex_6b.hex_2a.Thm_LateralTheory_E_LeafNegPf_res_isZero
-- name    : LateralTheory.E.LeafNegPf.res_isZero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:50:44.932511+00:00
-- url     : https://prove2.me/theorems/6b2ae426-136a-5524-8719-18f5c0941a7c
-- title:
--   Leaf Neg Pf: res is Zero
-- statement:
--   The Leaf Neg Pf construction uses the res is Zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafNegPf.lean#L16-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafNegPf.lean#L16-L19

import Definitions.hex_6b.hex_42.Def_Development_EtaleCohomology_EtaleSheaves_LeafDegCut
import Definitions.hex_b1.hex_d4.Def_Development_EtaleCohomology_EtaleSheaves_LeafNegPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafNegPf

theorem LateralTheory.E.LeafNegPf.res_isZero (R : Type) [CommRing R] (F : Shv R) (n : ℤ) (hn : n < 0) :
    IsZero ((res R F).X n) := by sorry
