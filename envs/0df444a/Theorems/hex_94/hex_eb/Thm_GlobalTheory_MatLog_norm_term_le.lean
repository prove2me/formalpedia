-- Prove2me | Theorems.hex_94.hex_eb.Thm_GlobalTheory_MatLog_norm_term_le
-- name    : GlobalTheory.MatLog.norm_term_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:55:37.119686+00:00
-- url     : https://prove2.me/theorems/94eb20fc-86f4-5fc8-a2c8-db8ac22a697f
-- title:
--   Mat Log: norm term le
-- statement:
--   The Mat Log construction uses the norm term le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryNearIdentityEqExpLogBound.lean#L31-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryNearIdentityEqExpLogBound.lean#L31-L35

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
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

theorem GlobalTheory.MatLog.norm_term_le (y : A) (k : ℕ) : ‖lc k • y ^ (k + 1)‖ ≤ ‖y‖ * ‖y‖ ^ k := by sorry
