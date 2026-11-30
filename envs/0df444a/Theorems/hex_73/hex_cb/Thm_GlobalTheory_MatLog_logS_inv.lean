-- Prove2me | Theorems.hex_73.hex_cb.Thm_GlobalTheory_MatLog_logS_inv
-- name    : GlobalTheory.MatLog.logS_inv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:43:02.818574+00:00
-- url     : https://prove2.me/theorems/73cbff52-10f9-59a3-b44a-e412f4ced8bc
-- title:
--   Mat Log: log S inv
-- statement:
--   The Mat Log construction uses the log S inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryNearIdentityEqExpLogBound.lean#L148-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryNearIdentityEqExpLogBound.lean#L148-L156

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

theorem GlobalTheory.MatLog.logS_inv {A : Type*} [NormedCommRing A] [NormedAlgebra ℂ A] [CompleteSpace A] (y w : A) (hy : ‖y‖ ≤ 1 / 4)
    (hw' : ‖w - 1‖ ≤ 1 / 4) (hw : w * (1 + y) = 1) : logS (w - 1) = -logS y := by sorry
