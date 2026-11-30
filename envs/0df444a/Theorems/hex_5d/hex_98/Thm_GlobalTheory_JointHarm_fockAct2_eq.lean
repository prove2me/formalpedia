-- Prove2me | Theorems.hex_5d.hex_98.Thm_GlobalTheory_JointHarm_fockAct2_eq
-- name    : GlobalTheory.JointHarm.fockAct2_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T08:47:13.659586+00:00
-- url     : https://prove2.me/theorems/5d980a72-f45a-4c01-8caa-933344a9e2f7
-- title:
--   Joint Harm: fock Act2 eq
-- statement:
--   The Joint Harm construction uses the fock Act2 eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LineKroneckerRightMatrixConjTranspose.lean#L252-L252
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LineKroneckerRightMatrixConjTranspose.lean#L252-L252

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

theorem GlobalTheory.JointHarm.fockAct2_eq (Z : Mat r s) : fockAct2 p q r s Z = omAct p q r s (kron2 p q Z) := by sorry
