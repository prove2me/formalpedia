-- Prove2me | Theorems.hex_57.hex_57.Thm_GlobalTheory_MatLog_eq_zero_of_exp_eq_one
-- name    : GlobalTheory.MatLog.eq_zero_of_exp_eq_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:43:07.118983+00:00
-- url     : https://prove2.me/theorems/5757db3d-94c6-537b-bdb8-0636b6e6e48e
-- title:
--   Mat Log: eq zero of exp eq one
-- statement:
--   The Mat Log construction uses the eq zero of exp eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryNearIdentityEqExpLogBound.lean#L138-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryNearIdentityEqExpLogBound.lean#L138-L146

import Mathlib
import Definitions.hex_f9.hex_23.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_OneMemNbh
import Definitions.hex_74.hex_b0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DiscreteBranchingUpq_57e5786fed140bc2
import Definitions.hex_e0.hex_49.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_L2OpNormConjTransposeExpMulSignMulExpSubLe
import Definitions.hex_9f.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryNearIdentityEqExpLogBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.MatLog
open NormedSpace

theorem GlobalTheory.MatLog.eq_zero_of_exp_eq_one {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] {z : A}
    (hz : ‖z‖ ≤ 2 / 3) (he : exp z = 1) : z = 0 := by sorry
