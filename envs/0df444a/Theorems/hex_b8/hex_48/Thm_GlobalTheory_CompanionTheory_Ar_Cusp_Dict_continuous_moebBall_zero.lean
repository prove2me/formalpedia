-- Prove2me | Theorems.hex_b8.hex_48.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_Dict_continuous_moebBall_zero
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.Dict.continuous_moebBall_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T17:31:13.85457+00:00
-- url     : https://prove2.me/theorems/b8480b07-c2a8-5aa7-9fb3-9397e66e48a3
-- title:
--   Dict: continuous moeb Ball zero
-- statement:
--   The Dict construction uses the continuous moeb Ball zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/BallMobiusZeroContinuous.lean#L54-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/BallMobiusZeroContinuous.lean#L54-L70

import Mathlib
import Definitions.hex_ff.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GroupDict
import Definitions.hex_88.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
import Definitions.hex_98.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsProved
import Definitions.hex_eb.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_Assembly
import Definitions.hex_ef.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IntEmbInjective
import Definitions.hex_6b.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BallMobiusZeroContinuous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.Dict
open Matrix GlobalTheory.CompanionTheory.Ar.Cusp
open scoped ComplexOrder
variable {Ψ : Type} [Fintype Ψ] {j j' n : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.Cusp.Dict.continuous_moebBall_zero (Ψ : Type) [Fintype Ψ] (j j' n : ℕ) (q : Ψ × Fin j × Fin j' ≃ Fin n)
    (X : Type) [TopologicalSpace X] (f : X → Ψ → Matrix (Sg j j') (Sg j j') ℂ)
    (hc : ∀ τ, Continuous fun x => f x τ) (hu : ∀ x τ, IsSgU (f x τ)) :
    Continuous fun x => moebBall q (f x) 0 := by sorry
