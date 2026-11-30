-- Prove2me | Theorems.hex_79.hex_cb.Thm_GlobalTheory_T_continuous_adelicThetaTransformSymplectic_of_decay
-- name    : GlobalTheory.T.continuous_adelicThetaTransformSymplectic_of_decay
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:47:29.143763+00:00
-- url     : https://prove2.me/theorems/79cb4029-8b04-5002-a24e-6116ad63b0cb
-- title:
--   T: continuous adelic Theta Transform Symplectic of decay
-- statement:
--   The T construction uses the continuous adelic Theta Transform Symplectic of decay property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousAdelicThetaTransformSymplecticOfDecayStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousAdelicThetaTransformSymplecticOfDecayStatement.lean#L10-L11

import Mathlib
import Definitions.hex_1f.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousAdelicThetaTransformSymplecticOfDecay
import Mathlib
import Definitions.hex_d7.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoMulInvOf
import Definitions.hex_8e.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousAdelicThetaTransformSymplecticOfDecayStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.SWQ GlobalTheory.ThetaTransform
open scoped Matrix Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.continuous_adelicThetaTransformSymplectic_of_decay : ∀ (F : Type) [Field F] [NumberField F] (N : ℕ) [Invertible (2 : AF F)] (ψ : AddChar (AF F) ℂ), IsTotallyReal F → IsCharAF F ψ → ∀ Φ : (Fin N → AF F) → ℂ, Decay Φ → Continuous (thV ψ Φ) := by sorry
