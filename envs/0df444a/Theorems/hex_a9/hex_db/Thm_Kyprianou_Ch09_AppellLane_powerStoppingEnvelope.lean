-- Prove2me | Theorems.hex_a9.hex_db.Thm_Kyprianou_Ch09_AppellLane_powerStoppingEnvelope
-- name    : Kyprianou.Ch09.AppellLane.powerStoppingEnvelope
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T04:24:38.847847+00:00
-- url     : https://prove2.me/theorems/a9dbed46-4f80-5bf1-9419-83002bf0c01e
-- title:
--   Optimal power payoff from a stopping envelope
-- statement:
--   Use the pointwise upper bound for every stop and equality at the weak barrier stop to identify the supremum over admissible stops.
-- source:
--   Kyprianou (2006), Chapter 9.

import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
import Mathlib.MeasureTheory.Integral.Bochner.Set
set_option autoImplicit false
open MeasureTheory Set Filter Kyprianou.Ch09.B1
open scoped NNReal

/-- A first-weak-passage power identity and a universal upper bound give
actual attainment of the stopping supremum; no selection witness is used. -/

theorem Kyprianou.Ch09.AppellLane.powerStoppingEnvelope {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) (ν : Measure E)
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (e : E → WithTop ℝ≥0)
    (n : ℕ) (Q : Polynomial ℝ) (q z x : ℝ) (hz : 0 ≤ z)
    (hCad : ∀ᵐ w ∂P, ∀ t : ℝ≥0, ContinuousWithinAt (fun s => X s w) (Ici t) t) :
    let τ := firstWeakAbove (fun t w => x + X t w) z
    let V := appellCandidateValue P ν X e Q z x
    AdmissibleStop F τ →
    (∀ σ, AdmissibleStop F σ →
      (∫ w, stoppedGain X (powerGain n) q x (fun _ => 0) σ w ∂P) ≤ V) →
    ((∫ w, match τ w with
      | ⊤ => (0 : ℝ)
      | (t : ℝ≥0) => Real.exp (-q * (t : ℝ)) * (x + X t w)^n ∂P) = V) →
    AdmissibleStop F τ ∧
      optionValue P F X (powerGain n) q x (fun _ => 0) = V ∧
      optionValue P F X (powerGain n) q x (fun _ => 0) =
        (∫ w, stoppedGain X (powerGain n) q x (fun _ => 0) τ w ∂P) := by sorry
