-- Prove2me | Theorems.hex_95.hex_1e.Thm_GlobalTheory_PhiUpperDeriv_differentiableAt_Phi
-- name    : GlobalTheory.PhiUpperDeriv.differentiableAt_Phi
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:18:38.36168+00:00
-- url     : https://prove2.me/theorems/951e588e-4912-43af-8fde-074f4eb286d4
-- title:
--   Phi Upper Deriv: differentiable At Phi
-- statement:
--   The Phi Upper Deriv construction uses the differentiable At Phi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FderivLeadingMinorPowerProductStrictUpperEqZero.lean#L44-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FderivLeadingMinorPowerProductStrictUpperEqZero.lean#L44-L50

import Mathlib
import Definitions.hex_6c.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FunJetApply
import Definitions.hex_b3.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ProdPartialZpow
import Definitions.hex_b1.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FderivLeadingMinorPowerProductStrictUpperEqZero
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
open GlobalTheory GlobalTheory.PhiUpperDeriv

theorem GlobalTheory.PhiUpperDeriv.differentiableAt_Phi {n : ℕ} (lam : Fin n → ℝ) {y : Matrix (Fin n) (Fin n) ℂ} (hy : y ∈ Omega n) :
    DifferentiableAt ℂ (Phi lam) y := by sorry
