-- Prove2me | Theorems.hex_56.hex_1d.Thm_GlobalTheory_JointHarm_omAct_odd
-- name    : GlobalTheory.JointHarm.omAct_odd
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:47:31.06366+00:00
-- url     : https://prove2.me/theorems/561d644b-2d41-59c7-a08d-b44fd8579ca9
-- title:
--   Joint Harm: om Act odd
-- statement:
--   The Joint Harm construction uses the om Act odd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LineKroneckerRightMatrixConjTranspose.lean#L147-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LineKroneckerRightMatrixConjTranspose.lean#L147-L157

import Mathlib
import Definitions.hex_f8.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ISupEigenspaceEqTop
import Definitions.hex_60.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LineKroneckerRightMatrixConjTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.Capelli Formalism.BasicNotions.TH GlobalTheory.FockAlg
open GlobalTheory GlobalTheory.JointHarm
variable {p q r s : ℕ}

theorem GlobalTheory.JointHarm.omAct_odd {M : Matrix (Ln p q r s) (Ln p q r s) ℂ} (h : Odd' M) :
    omAct p q r s M = upOp M + dnOp M := by sorry
