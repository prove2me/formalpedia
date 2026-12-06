-- Prove2me | Theorems.hex_b7.hex_eb.Thm_Kyprianou_Ch09_McKean_stoppingEnvelopeAssembly
-- name    : Kyprianou.Ch09.McKean.stoppingEnvelopeAssembly
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T19:18:55.059389+00:00
-- url     : https://prove2.me/theorems/b7ebc13d-11ec-5799-a1ce-480e3bd2e72b
-- title:
--   Value and optimality from an excessive stopped-payoff envelope
-- statement:
--   A majorant of the gain whose expected stopped candidate value never exceeds its value at the start is an upper bound for the option. If an admissible stop has both exact candidate expectation and payoff contact, it attains that bound. Infinite stops yield zero.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open MeasureTheory Filter Set
open scoped NNReal
set_option autoImplicit false

/-- An integrable excessive majorant whose candidate threshold attains
contact gives the source option value, with no finiteness imposed on
the allowed stopping times. The stopped value at infinity is zero. -/

theorem Kyprianou.Ch09.McKean.stoppingEnvelopeAssembly {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (G V : ℝ → ℝ) (q x : ℝ)
    (hMajor : ∀ z : ℝ, G z ≤ V z)
    (hIntG : ∀ τ, Kyprianou.Ch09.B1.AdmissibleStop F τ →
      Integrable (Kyprianou.Ch09.B1.stoppedGain X G q x (fun _ => 0) τ) P)
    (hIntV : ∀ τ, Kyprianou.Ch09.B1.AdmissibleStop F τ →
      Integrable (Kyprianou.Ch09.B1.stoppedGain X V q x (fun _ => 0) τ) P)
    (hUpper : ∀ τ, Kyprianou.Ch09.B1.AdmissibleStop F τ →
      (∫ ω, Kyprianou.Ch09.B1.stoppedGain X V q x (fun _ => 0) τ ω ∂P) ≤ V x)
    (τstar : Ω → WithTop ℝ≥0) (hst : Kyprianou.Ch09.B1.AdmissibleStop F τstar)
    (hContact : Kyprianou.Ch09.B1.stoppedGain X G q x (fun _ => 0) τstar =ᵐ[P]
      Kyprianou.Ch09.B1.stoppedGain X V q x (fun _ => 0) τstar)
    (hExact : (∫ ω, Kyprianou.Ch09.B1.stoppedGain X V q x (fun _ => 0) τstar ω ∂P) = V x) :
    Kyprianou.Ch09.B1.optionValue P F X G q x (fun _ => 0) = V x ∧
    Kyprianou.Ch09.B1.optionValue P F X G q x (fun _ => 0) =
      ∫ ω, Kyprianou.Ch09.B1.stoppedGain X G q x (fun _ => 0) τstar ω ∂P := by sorry
