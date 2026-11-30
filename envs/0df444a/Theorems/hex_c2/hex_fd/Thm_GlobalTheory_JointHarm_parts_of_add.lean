-- Prove2me | Theorems.hex_c2.hex_fd.Thm_GlobalTheory_JointHarm_parts_of_add
-- name    : GlobalTheory.JointHarm.parts_of_add
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:13:42.479872+00:00
-- url     : https://prove2.me/theorems/c2fd9a8f-7d96-54d0-a8a8-ff8e691f1a65
-- title:
--   Joint Harm: parts of add
-- statement:
--   The Joint Harm construction uses the parts of add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LineKroneckerRightMatrixConjTranspose.lean#L94-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LineKroneckerRightMatrixConjTranspose.lean#L94-L129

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
variable {σ : Type}

theorem GlobalTheory.JointHarm.parts_of_add (U D : Module.End ℂ (MvPolynomial σ ℂ))
    (hU : ∀ d P, P.IsHomogeneous d → (U P).IsHomogeneous (d + 2))
    (hD : ∀ d P, P.IsHomogeneous d → (D P).IsHomogeneous (d - 2))
    (hD0 : ∀ d < 2, ∀ P, P.IsHomogeneous d → D P = 0) (P : MvPolynomial σ ℂ) :
    plusPart (U + D) P = U P ∧ minusPart (U + D) P = D P := by sorry
