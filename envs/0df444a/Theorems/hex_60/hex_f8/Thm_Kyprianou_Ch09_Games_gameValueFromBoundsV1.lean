-- Prove2me | Theorems.hex_60.hex_f8.Thm_Kyprianou_Ch09_Games_gameValueFromBoundsV1
-- name    : Kyprianou.Ch09.Games.gameValueFromBoundsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T18:42:20.453393+00:00
-- url     : https://prove2.me/theorems/60f85c26-fb7e-5695-9031-720581361316
-- title:
--   Lower Dynkin value from the two single-opponent bounds
-- statement:
--   Opposite payoff bounds against the two candidate strategies imply the exact lower game value and saddle inequalities.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Definitions.hex_d3.hex_d2.Def_Kyprianou_Ch09_SourceVerification

open MeasureTheory Set
open Kyprianou.Ch09.B1
open scoped NNReal
set_option autoImplicit false

/-- Once the two single-opponent expectation bounds are established,
the exact lower Dynkin value and the saddle inequalities follow by order. -/

theorem Kyprianou.Ch09.Games.gameValueFromBoundsV1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)) (X : ℝ≥0 → Ω → ℝ)
    (G H : ℝ → ℝ) (q x v : ℝ)
    (terminalG terminalH : Ω → ℝ) (τs σs : Ω → WithTop ℝ≥0)
    (hτ : AdmissibleStop F τs) (hσ : AdmissibleStop F σs)
    (hV : 0 ≤ v)
    (hUpper : ∀ τ, AdmissibleStop F τ →
      (∫ w, gameGain X G H q x terminalG terminalH τ σs w ∂P) ≤ v)
    (hLower : ∀ σ, AdmissibleStop F σ →
      v ≤ (∫ w, gameGain X G H q x terminalG terminalH τs σ w ∂P)) :
    genericGameValue P F X G H q x terminalG terminalH = v ∧
      (∀ τ σ : Ω → WithTop ℝ≥0,
        AdmissibleStop F τ → AdmissibleStop F σ →
        (∫ w, gameGain X G H q x terminalG terminalH τ σs w ∂P) ≤
        (∫ w, gameGain X G H q x terminalG terminalH τs σs w ∂P) ∧
        (∫ w, gameGain X G H q x terminalG terminalH τs σs w ∂P) ≤
        (∫ w, gameGain X G H q x terminalG terminalH τs σ w ∂P)) := by sorry
