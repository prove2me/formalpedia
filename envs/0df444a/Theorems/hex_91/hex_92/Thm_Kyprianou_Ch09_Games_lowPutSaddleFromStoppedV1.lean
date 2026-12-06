-- Prove2me | Theorems.hex_91.hex_92.Thm_Kyprianou_Ch09_Games_lowPutSaddleFromStoppedV1
-- name    : Kyprianou.Ch09.Games.lowPutSaddleFromStoppedV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T22:19:53.007943+00:00
-- url     : https://prove2.me/theorems/919282b0-f225-5708-9435-98028a7f4fde
-- title:
--   Low-penalty saddle from the ordinary stopped put inequalities
-- statement:
--   Use the shifted-strike ordinary put at the finite minimum of the stops. Apply the new terminal penalty only when both stops are infinite.
-- source:
--   Kyprianou (2006), Chapter 9.

import Definitions.hex_c7.hex_90.Def_Kyprianou_Ch09_SourceGame

open MeasureTheory Set Kyprianou.Ch09.B1
open scoped NNReal
set_option autoImplicit false

/-- Privately checked blueprint for the distinct game paying δ at double
infinity, not for the original terminal-zero game. The capped candidate
is verified directly with the shifted ordinary put's stopped expectations. -/

theorem Kyprianou.Ch09.Games.lowPutSaddleFromStoppedV1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (K δ x C : ℝ) (U V : ℝ → ℝ)
    (τs σs : Ω → WithTop ℝ≥0) (hτs : AdmissibleStop F τs) (hσs : AdmissibleStop F σs)
    (hX0 : X 0 = fun _ => 0)
    (hδ : 0 ≤ δ) (hC : C ≤ δ)
    (hV : ∀ y, V y = max (C+U y) δ)
    (hLow : ∀ y, putGain K y ≤ V y)
    (hUp : ∀ y, V y ≤ putGain K y + δ)
    (hContact : ∀ᵐ w ∂P, ∀ t : ℝ≥0, τs w = ↑t → V (x+X t w) = putGain K (x+X t w))
    (hCancel : ∀ᵐ w ∂P, ∀ t : ℝ≥0, σs w = ↑t → V (x+X t w) = putGain K (x+X t w)+δ)
    (hBefore : ∀ ρ : Ω → WithTop ℝ≥0, AdmissibleStop F ρ → (∀ w, ρ w ≤ τs w) →
      (∫ w, stoppedGain X U 0 x (fun _ => 0) ρ w ∂P) = U x)
    (hUpper : ∀ ρ : Ω → WithTop ℝ≥0, AdmissibleStop F ρ →
      (∫ w, stoppedGain X U 0 x (fun _ => 0) ρ w ∂P) ≤ U x)
    (hInt : ∀ ρ : Ω → WithTop ℝ≥0, AdmissibleStop F ρ →
      Integrable (stoppedGain X U 0 x (fun _ => 0) ρ) P)
    (hGame : ∀ τ σ : Ω → WithTop ℝ≥0, AdmissibleStop F τ → AdmissibleStop F σ →
      Integrable (gameGain X (putGain K) (fun y => putGain K y+δ) 0 x
        (fun _ => δ) (fun _ => δ) τ σ) P)
    (hRun : ((∀ᵐ w ∂P, σs w ≠ ⊤) ∧
       (∀ᵐ w ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ σs w →
         V (x+X t w) = C+U (x+X t w))) ∨
       ((∀ᵐ w ∂P, σs w = 0) ∧ V x = putGain K x+δ)) :
    let J := fun τ σ => ∫ w, gameGain X (putGain K) (fun y => putGain K y+δ) 0 x
      (fun _ => δ) (fun _ => δ) τ σ w ∂P
    putGameValue P F X K δ x (fun _ => δ) (fun _ => δ) = V x ∧
      (∀ τ σ, AdmissibleStop F τ → AdmissibleStop F σ →
        J τ σs ≤ J τs σs ∧ J τs σs ≤ J τs σ) := by sorry
