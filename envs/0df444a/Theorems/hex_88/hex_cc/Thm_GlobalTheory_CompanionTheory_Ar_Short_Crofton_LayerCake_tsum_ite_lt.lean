-- Prove2me | Theorems.hex_88.hex_cc.Thm_GlobalTheory_CompanionTheory_Ar_Short_Crofton_LayerCake_tsum_ite_lt
-- name    : GlobalTheory.CompanionTheory.Ar.Short.Crofton.LayerCake.tsum_ite_lt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T13:15:56.868481+00:00
-- url     : https://prove2.me/theorems/88cc15c2-7ab7-5e3c-9db0-8bc358de2568
-- title:
--   Layer Cake: tsum ite lt
-- statement:
--   The Layer Cake construction uses the tsum ite lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/RandomSetSumExpectation.lean#L149-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/RandomSetSumExpectation.lean#L149-L155

import Mathlib
import Definitions.hex_3c.hex_68.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsScaleStable
import Definitions.hex_cd.hex_03.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_RandomSetSumExpectation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory.Heights₂.Heights MeasureTheory MvPolynomial Matrix GlobalTheory.CompanionTheory.Ar.Short.Crofton
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Short GlobalTheory.CompanionTheory.Ar.Short.Crofton GlobalTheory.CompanionTheory.Ar.Short.Crofton.LayerCake

theorem GlobalTheory.CompanionTheory.Ar.Short.Crofton.LayerCake.tsum_ite_lt {Y : Type} (S : Set Y) (φ : Y → ℝ≥0∞) (s : ℝ≥0∞) :
    ∑' y : S, (if s < φ y then (1 : ℝ≥0∞) else 0) =
      (((S ∩ {y | s < φ y}).encard : ℕ∞) : ℝ≥0∞) := by sorry
