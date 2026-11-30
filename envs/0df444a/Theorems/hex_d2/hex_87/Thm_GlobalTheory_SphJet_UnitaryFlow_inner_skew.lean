-- Prove2me | Theorems.hex_d2.hex_87.Thm_GlobalTheory_SphJet_UnitaryFlow_inner_skew
-- name    : GlobalTheory.SphJet.UnitaryFlow.inner_skew
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T02:05:49.748856+00:00
-- url     : https://prove2.me/theorems/d2873248-04d6-5c14-97e2-1b8e0c9a7eb8
-- title:
--   Unitary Flow: inner skew
-- statement:
--   The Unitary Flow construction uses the inner skew property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryFlowCoeffEqOfTaylorSeries.lean#L27-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryFlowCoeffEqOfTaylorSeries.lean#L27-L38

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

theorem GlobalTheory.SphJet.UnitaryFlow.inner_skew (U : ℝ → (H →L[ℂ] H)) (x : ℕ → H) (h0 : U 0 = 1)
    (hn : ∀ t v, ‖U t v‖ = ‖v‖)
    (hd : ∀ m, HasDerivAt (fun t => U t (x m)) (x (m + 1)) 0) (i k : ℕ) :
    ⟪x (i + 1), x k⟫_ℂ = -⟪x i, x (k + 1)⟫_ℂ := by sorry
