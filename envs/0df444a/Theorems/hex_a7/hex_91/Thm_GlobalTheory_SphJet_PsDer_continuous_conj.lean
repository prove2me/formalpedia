-- Prove2me | Theorems.hex_a7.hex_91.Thm_GlobalTheory_SphJet_PsDer_continuous_conj
-- name    : GlobalTheory.SphJet.PsDer.continuous_conj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T14:22:02.563154+00:00
-- url     : https://prove2.me/theorems/a791577d-6d58-5862-8b96-83a7fda68849
-- title:
--   Ps Der: continuous conj
-- statement:
--   The Ps Der construction uses the continuous conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/InnerFderivKAveragedMinorOperatorIntegral.lean#L64-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/InnerFderivKAveragedMinorOperatorIntegral.lean#L64-L74

import Mathlib
import Definitions.hex_6c.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FunJetApply
import Definitions.hex_5f.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiHolomorphicNearPositiveMatricesAtOne
import Definitions.hex_c1.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InnerFderivKAveragedMinorOperatorIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.SphJet
open scoped InnerProductSpace ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.SphJet GlobalTheory.SphJet.PsDer
variable {n : ℕ}
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem GlobalTheory.SphJet.PsDer.continuous_conj {ε : Fin n → Bool} {X : Type} [TopologicalSpace X] {f : X → KG ε}
    {g : X → Matrix (Fin n) (Fin n) ℂ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun p => (toMK (f p))⁻¹ * g p * toMK (f p)) := by sorry
