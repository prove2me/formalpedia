-- Prove2me | Theorems.hex_bb.hex_fe.Thm_LateralTheory_E_PointEvaluationWitness_proper_base_change_closed_fiber_strictly_henselian_equivalence_holds
-- name    : LateralTheory.E.PointEvaluationWitness.proper_base_change_closed_fiber_strictly_henselian_equivalence_holds
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:04:55.094226+00:00
-- url     : https://prove2.me/theorems/bbfea258-2b30-453e-bd8d-322052667a61
-- title:
--   Point Evaluation Witness: proper base change closed fiber strictly henselian equivalence holds
-- statement:
--   The Point Evaluation Witness construction uses the proper base change closed fiber strictly henselian equivalence holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/PointEvaluationWitness.lean#L73-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/PointEvaluationWitness.lean#L73-L85

import Definitions.hex_5a.hex_7b.Def_Development_EtaleCohomology_EtaleSheaves_ClosedPointLifts_ClosedLift
import Definitions.hex_84.hex_8f.Def_Development_EtaleCohomology_EtaleSheaves_LeafConeZeroPf
import Definitions.hex_49.hex_d6.Def_Development_EtaleCohomology_EtaleSheaves_PointEvaluationWitness
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.PointEvaluationWitness
open LateralTheory.E.E4 LateralTheory.E.LeafGhostCut LateralTheory.E.SecondDegreeKilling LateralTheory.E.LeafPtWPf

theorem LateralTheory.E.PointEvaluationWitness.proper_base_change_closed_fiber_strictly_henselian_equivalence_holds : ProperBaseChangeClosedFiberStrictlyHenselianEquivalence := by sorry
