-- Prove2me | Theorems.hex_d6.hex_c9.Thm_GlobalTheory_JointHarm_mixed_diag
-- name    : GlobalTheory.JointHarm.mixed_diag
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:13:40.836766+00:00
-- url     : https://prove2.me/theorems/d6c9972e-a4b4-58df-aed2-acd08f6b7731
-- title:
--   Joint Harm: mixed diag
-- statement:
--   The Joint Harm construction uses the mixed diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PderivEqZeroOfColOp.lean#L114-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PderivEqZeroOfColOp.lean#L114-L118

import Mathlib
import Definitions.hex_60.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LineKroneckerRightMatrixConjTranspose
import Definitions.hex_bb.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PderivEqZeroOfColOp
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
variable {σ : Type} {k l n : ℕ}

theorem GlobalTheory.JointHarm.mixed_diag (z : Fin k × Fin n → σ) (y : Fin l × Fin n → σ) :
    ⨆ κ : Fin n → ℤ, (⨅ i, Module.End.eigenspace (mixedOp ℂ z y i i) (κ i : ℂ)) = ⊤ := by sorry
