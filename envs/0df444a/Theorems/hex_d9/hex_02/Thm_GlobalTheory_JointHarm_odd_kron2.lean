-- Prove2me | Theorems.hex_d9.hex_02.Thm_GlobalTheory_JointHarm_odd_kron2
-- name    : GlobalTheory.JointHarm.odd_kron2
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T08:46:47.921514+00:00
-- url     : https://prove2.me/theorems/d902024b-e56b-43cc-aa8d-dcdefbbd5dae
-- title:
--   Joint Harm: odd kron2
-- statement:
--   The Joint Harm construction uses the odd kron2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LineKroneckerRightMatrixConjTranspose.lean#L264-L272
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LineKroneckerRightMatrixConjTranspose.lean#L264-L272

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

theorem GlobalTheory.JointHarm.odd_kron2 {Z : Mat r s} (h : IsPC Z) : Odd' (kron2 p q Z) := by sorry
