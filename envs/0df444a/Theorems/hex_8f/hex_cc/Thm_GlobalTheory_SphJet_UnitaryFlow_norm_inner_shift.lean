-- Prove2me | Theorems.hex_8f.hex_cc.Thm_GlobalTheory_SphJet_UnitaryFlow_norm_inner_shift
-- name    : GlobalTheory.SphJet.UnitaryFlow.norm_inner_shift
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T02:05:48.281077+00:00
-- url     : https://prove2.me/theorems/8fcc9bd5-cd36-524a-8432-f645dc4bfc44
-- title:
--   Unitary Flow: norm inner shift
-- statement:
--   The Unitary Flow construction uses the norm inner shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryFlowCoeffEqOfTaylorSeries.lean#L40-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryFlowCoeffEqOfTaylorSeries.lean#L40-L46

import Mathlib
import Definitions.hex_6c.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FunJetApply
import Definitions.hex_b2.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryFlowCoeffEqOfTaylorSeries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.SphJet
open scoped InnerProductSpace ComplexOrder Matrix.Norms.L2Operator
open GlobalTheory GlobalTheory.SphJet GlobalTheory.SphJet.UnitaryFlow
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem GlobalTheory.SphJet.UnitaryFlow.norm_inner_shift (x : ℕ → H)
    (h : ∀ i k, ⟪x (i + 1), x k⟫_ℂ = -⟪x i, x (k + 1)⟫_ℂ) (i k : ℕ) :
    ‖⟪x i, x k⟫_ℂ‖ = ‖⟪x 0, x (i + k)⟫_ℂ‖ := by sorry
