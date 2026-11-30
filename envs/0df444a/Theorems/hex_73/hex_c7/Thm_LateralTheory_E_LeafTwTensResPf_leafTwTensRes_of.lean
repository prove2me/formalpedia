-- Prove2me | Theorems.hex_73.hex_c7.Thm_LateralTheory_E_LeafTwTensResPf_leafTwTensRes_of
-- name    : LateralTheory.E.LeafTwTensResPf.leafTwTensRes_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:36:51.002152+00:00
-- url     : https://prove2.me/theorems/73c7fe16-35aa-5543-9250-1377c851709f
-- title:
--   Leaf Tw Tens Res Pf: leaf Tw Tens Res of
-- statement:
--   The Leaf Tw Tens Res Pf construction uses the leaf Tw Tens Res of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTwTensResPf.lean#L26-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTwTensResPf.lean#L26-L28

import Definitions.hex_16.hex_c2.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwPairExistsPf
import Definitions.hex_85.hex_a7.Def_Development_EtaleCohomology_TateTwists_EtaleTensorPairTwistResolutionMul
import Mathlib.CategoryTheory.Abelian.Injective.Extend
import Definitions.hex_e3.hex_7a.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwTensResPf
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
open LateralTheory LateralTheory.E LateralTheory.E.LeafTwTensResPf

theorem LateralTheory.E.LeafTwTensResPf.leafTwTensRes_of (h1 : LeafTensTwres) (h2 : LeafResFlat) : LateralTheory.E.LeafTwPairExistsPf.LeafTwTensRes := by sorry
