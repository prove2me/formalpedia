-- Prove2me | Theorems.hex_be.hex_01.Thm_P2M_GlobalTheory_MatLog_norm_logS_le__df254333a3bf
-- name    : P2M_GlobalTheory_MatLog_norm_logS_le__df254333a3bf
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:10:07.779195+00:00
-- url     : https://prove2.me/theorems/be01fbc7-2277-56a9-afc6-f278023fa016
-- title:
--   P2 M Global Theory Mat Log norm log S le  df254333a3bf: P2 M Global Theory Mat Log norm log S le  df254333a3bf
-- statement:
--   The P2 M Global Theory Mat Log norm log S le  df254333a3bf construction uses the P2 M Global Theory Mat Log norm log S le  df254333a3bf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryNearIdentityEqExpLogBound.lean#L43-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryNearIdentityEqExpLogBound.lean#L43-L48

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

theorem P2M_GlobalTheory_MatLog_norm_logS_le__df254333a3bf {y : A} (hy : ‖y‖ ≤ 1 / 4) : ‖logS y‖ ≤ 4 / 3 * ‖y‖ := by sorry

alias «GlobalTheory».«MatLog».«norm_logS_le'» := P2M_GlobalTheory_MatLog_norm_logS_le__df254333a3bf
