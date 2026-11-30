-- Prove2me | Theorems.hex_58.hex_ad.Thm_LateralTheory_E_LeafTwPairHtpyPf_LeafTwTensExists_of
-- name    : LateralTheory.E.LeafTwPairHtpyPf.LeafTwTensExists_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T21:09:02.376243+00:00
-- url     : https://prove2.me/theorems/58adf327-23fd-5893-87fd-8e0328f18dc7
-- title:
--   Leaf Tw Pair Htpy Pf: Leaf Tw Tens Exists of
-- statement:
--   The Leaf Tw Pair Htpy Pf construction uses the Leaf Tw Tens Exists of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTwTensExistsPf.lean#L177-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTwTensExistsPf.lean#L177-L179

import Definitions.hex_61.hex_f6.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwPairHtpyPf
import Definitions.hex_0c.hex_49.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwTensExistsPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC MonoidalCategory
open scoped TensorProduct DirectSum

theorem LateralTheory.E.LeafTwPairHtpyPf.LeafTwTensExists_of : LateralTheory.E.LeafTwPairHtpyPf.LeafTwTensExists := by sorry
