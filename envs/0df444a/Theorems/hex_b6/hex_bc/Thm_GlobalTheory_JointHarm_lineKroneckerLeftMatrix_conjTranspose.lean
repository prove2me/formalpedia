-- Prove2me | Theorems.hex_b6.hex_bc.Thm_GlobalTheory_JointHarm_lineKroneckerLeftMatrix_conjTranspose
-- name    : GlobalTheory.JointHarm.lineKroneckerLeftMatrix_conjTranspose
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:48:57.724998+00:00
-- url     : https://prove2.me/theorems/b6bce747-f318-5bdc-833a-c1fe70b3b57b
-- title:
--   Joint Harm: line Kronecker Left Matrix conj Transpose
-- statement:
--   The Joint Harm construction uses the line Kronecker Left Matrix conj Transpose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LineKroneckerRightMatrixConjTranspose.lean#L279-L283
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LineKroneckerRightMatrixConjTranspose.lean#L279-L283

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

theorem GlobalTheory.JointHarm.lineKroneckerLeftMatrix_conjTranspose (Z : Mat p q) :
    kron1 r s Z = (kron1 r s Z.conjTranspose).conjTranspose := by sorry
