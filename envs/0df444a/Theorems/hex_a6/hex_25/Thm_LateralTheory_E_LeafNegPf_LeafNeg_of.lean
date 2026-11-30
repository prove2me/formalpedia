-- Prove2me | Theorems.hex_a6.hex_25.Thm_LateralTheory_E_LeafNegPf_LeafNeg_of
-- name    : LateralTheory.E.LeafNegPf.LeafNeg_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:55:27.108312+00:00
-- url     : https://prove2.me/theorems/a625c1ef-087c-5e37-a345-8affa86f8cf1
-- title:
--   Leaf Neg Pf: Leaf Neg of
-- statement:
--   The Leaf Neg Pf construction uses the Leaf Neg of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafNegPf.lean#L36-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafNegPf.lean#L36-L45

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

theorem LateralTheory.E.LeafNegPf.LeafNeg_of : LateralTheory.E.LeafDegCut.LeafNeg := by sorry
