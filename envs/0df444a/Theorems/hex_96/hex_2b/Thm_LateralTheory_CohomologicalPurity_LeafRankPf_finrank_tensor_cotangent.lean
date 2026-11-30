-- Prove2me | Theorems.hex_96.hex_2b.Thm_LateralTheory_CohomologicalPurity_LeafRankPf_finrank_tensor_cotangent
-- name    : LateralTheory.CohomologicalPurity.LeafRankPf.finrank_tensor_cotangent
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:32:55.311291+00:00
-- url     : https://prove2.me/theorems/962b0493-2f2f-507d-a372-4421ff33ec49
-- title:
--   Leaf Rank Pf: finrank tensor cotangent
-- statement:
--   The Leaf Rank Pf construction uses the finrank tensor cotangent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafRankPf.lean#L15-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafRankPf.lean#L15-L39

import Definitions.hex_83.hex_99.Def_Development_EtaleCohomology_CohomologicalPurity_LeafChartCut
import Definitions.hex_77.hex_91.Def_Development_EtaleCohomology_CohomologicalPurity_LeafRankPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.LeafRankPf

theorem LateralTheory.CohomologicalPurity.LeafRankPf.finrank_tensor_cotangent {A K : Type*} [CommRing A] [Field K] [Algebra A K] (J : Ideal A)
    (hJ : ∀ a ∈ J, algebraMap A K a = 0) :
    Module.finrank K (K ⊗[A] J) = Module.finrank K (K ⊗[A] J.Cotangent) := by sorry
