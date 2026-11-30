-- Prove2me | Theorems.hex_61.hex_ed.Thm_LateralTheory_E_CupProductRingLaws_LeafTwPairUnique_of
-- name    : LateralTheory.E.CupProductRingLaws.LeafTwPairUnique_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:34:19.306779+00:00
-- url     : https://prove2.me/theorems/61ed39f8-2f9e-5c09-9272-7984c4c0b2dc
-- title:
--   Cup Product Ring Laws: Leaf Tw Pair Unique of
-- statement:
--   The Cup Product Ring Laws construction uses the Leaf Tw Pair Unique of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTwPairUniquePf.lean#L46-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTwPairUniquePf.lean#L46-L49

import Definitions.hex_7c.hex_00.Def_Development_EtaleCohomology_EtaleSheaves_CupProductRingLaws
import Definitions.hex_92.hex_f2.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwPairUniquePf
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
open LateralTheory.E.LeafTwPairUniquePf

theorem LateralTheory.E.CupProductRingLaws.LeafTwPairUnique_of (hc : LateralTheory.E.CupProductRingLaws.LeafCupSpec) (hh : LeafTwPairHtpy)
    (ha : LeafHtpyAW) : LateralTheory.E.CupProductRingLaws.LeafTwPairUnique := by sorry
