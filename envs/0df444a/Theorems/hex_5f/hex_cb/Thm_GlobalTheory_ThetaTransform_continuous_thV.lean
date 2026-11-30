-- Prove2me | Theorems.hex_5f.hex_cb.Thm_GlobalTheory_ThetaTransform_continuous_thV
-- name    : GlobalTheory.ThetaTransform.continuous_thV
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:03:57.559126+00:00
-- url     : https://prove2.me/theorems/5fcb7ed7-35e9-5fe9-bbbc-64d32ecf830d
-- title:
--   Theta Transform: continuous th V
-- statement:
--   The Theta Transform construction uses the continuous th V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousAdelicThetaTransformSymplecticOfDecay.lean#L10-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousAdelicThetaTransformSymplecticOfDecay.lean#L10-L54

import Mathlib
import Definitions.hex_d7.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoMulInvOf
import Definitions.hex_2e.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsSummableMajorantRationalVectorsLocallyUnif
import Definitions.hex_1f.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousAdelicThetaTransformSymplecticOfDecay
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
open GlobalTheory GlobalTheory.ThetaTransform

theorem GlobalTheory.ThetaTransform.continuous_thV : ∀ (F : Type) [Field F] [NumberField F] (N : ℕ) [Invertible (2 : AF F)]
    (ψ : AddChar (AF F) ℂ), IsTotallyReal F → IsCharAF F ψ → ∀ Φ : (Fin N → AF F) → ℂ, Decay Φ →
      Continuous (thV ψ Φ) := by sorry
