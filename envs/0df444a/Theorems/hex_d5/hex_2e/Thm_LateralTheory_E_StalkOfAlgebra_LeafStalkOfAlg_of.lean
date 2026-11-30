-- Prove2me | Theorems.hex_d5.hex_2e.Thm_LateralTheory_E_StalkOfAlgebra_LeafStalkOfAlg_of
-- name    : LateralTheory.E.StalkOfAlgebra.LeafStalkOfAlg_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:31:56.913255+00:00
-- url     : https://prove2.me/theorems/d52ef8b8-3e7f-5c2e-aa22-7f66d2930530
-- title:
--   Stalk Of Algebra: Leaf Stalk Of Alg of
-- statement:
--   The Stalk Of Algebra construction uses the Leaf Stalk Of Alg of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafStalkOfAlgOf.lean#L51-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafStalkOfAlgOf.lean#L51-L66

import Definitions.hex_c4.hex_5a.Def_Development_EtaleCohomology_EtaleSheaves_LeafSpreadSmooth1Of
import Definitions.hex_82.hex_e3.Def_Development_EtaleCohomology_EtaleSheaves_LeafStalkOfAlgOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4 LateralTheory.E.LeafDescendVCut TensorProduct
open LateralTheory LateralTheory.E LateralTheory.E.StalkOfAlgebra

theorem LateralTheory.E.StalkOfAlgebra.LeafStalkOfAlg_of : LateralTheory.E.SpreadingOutSmoothness.LeafStalkOfAlg := by sorry
