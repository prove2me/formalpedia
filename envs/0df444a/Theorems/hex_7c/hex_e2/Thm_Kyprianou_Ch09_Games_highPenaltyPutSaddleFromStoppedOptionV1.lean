-- Prove2me | Theorems.hex_7c.hex_e2.Thm_Kyprianou_Ch09_Games_highPenaltyPutSaddleFromStoppedOptionV1
-- name    : Kyprianou.Ch09.Games.highPenaltyPutSaddleFromStoppedOptionV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T19:19:19.20892+00:00
-- url     : https://prove2.me/theorems/7ce29856-7b62-5e71-99d9-f08715c532ee
-- title:
--   The high-penalty saddle from the stopped put identity
-- statement:
--   A perpetual put with exact stopped expected value up to its optimal exercise and bounded by the upper payoff also solves the zero-terminal high-penalty game.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Definitions.hex_c7.hex_90.Def_Kyprianou_Ch09_SourceGame
import Theorems.hex_60.hex_f8.Thm_Kyprianou_Ch09_Games_gameValueFromBoundsV1

set_option autoImplicit false
open MeasureTheory Set
open Kyprianou.Ch09.B1 Kyprianou.Ch09.Games
open scoped NNReal

/-- The high-penalty branch follows from a one-player put candidate,
its stopped expected-value equality, and its premium upper bound.
The minimizer's never-cancel strategy uses the zero-terminal contract. -/

theorem Kyprianou.Ch09.Games.highPenaltyPutSaddleFromStoppedOptionV1 {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)) (X : ℝ≥0 → Ω → ℝ)
    (K δ x : ℝ) (V : ℝ → ℝ) (τs : Ω → WithTop ℝ≥0)
    (hτs : AdmissibleStop F τs)
    (hV0 : 0 ≤ V x)
    (hVopt : optionValue P F X (putGain K) 0 x (fun _ => 0) = V x)
    (hK : 0 ≤ K)
    (hVupper : ∀ y : ℝ, V y ≤ putGain K y + δ)
    (hVC : ∀ᵐ w ∂P, ∀ t : ℝ≥0, τs w = ↑t → V (x + X t w) = putGain K (x+X t w))
    (hBefore : ∀ ρ : Ω → WithTop ℝ≥0, AdmissibleStop F ρ → (∀ w, ρ w ≤ τs w) →
      Integrable (stoppedGain X V 0 x (fun _ => 0) ρ) P ∧
      (∫ w, stoppedGain X V 0 x (fun _ => 0) ρ w ∂P) = V x)
    (hPay : ∀ σ : Ω → WithTop ℝ≥0, AdmissibleStop F σ →
      Integrable (gameGain X (putGain K) (fun y => putGain K y + δ)
        0 x (fun _ => 0) (fun _ => δ) τs σ) P) :
    penalisedPutGame P F X K δ x = V x ∧
      PutGameSaddle P F X K δ x τs (fun _ => ⊤) := by sorry
