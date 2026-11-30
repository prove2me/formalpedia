-- Prove2me | Theorems.hex_9a.hex_cd.Thm_LateralTheory_E_LeafTwPairUniquePf_LeafTwPairHtpy_of
-- name    : LateralTheory.E.LeafTwPairUniquePf.LeafTwPairHtpy_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:41:17.944216+00:00
-- url     : https://prove2.me/theorems/9acd68b7-79dc-5388-b818-42b1f49c738b
-- title:
--   Leaf Tw Pair Unique Pf: Leaf Tw Pair Htpy of
-- statement:
--   The Leaf Tw Pair Unique Pf construction uses the Leaf Tw Pair Htpy of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTwPairHtpyPf.lean#L73-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTwPairHtpyPf.lean#L73-L84

import Definitions.hex_92.hex_f2.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwPairUniquePf
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_61.hex_f6.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwPairHtpyPf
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
open LateralTheory.E.LeafTwPairHtpyPf

theorem LateralTheory.E.LeafTwPairUniquePf.LeafTwPairHtpy_of (hE : LeafTwTensExists) (hF : LeafTensFactor) (hR : LeafTwTensRes)
    (hH : LeafTwResHtpy) : LateralTheory.E.LeafTwPairUniquePf.LeafTwPairHtpy := by sorry
