-- Prove2me | Theorems.hex_56.hex_4c.Thm_RefractedLevy2010_Bridges_poissonMeshErrorVanishes
-- name    : RefractedLevy2010.Bridges.poissonMeshErrorVanishes
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T14:38:13.67263+00:00
-- url     : https://prove2.me/theorems/564c3a68-d4ba-59d2-962a-cc94738d9d05
-- title:
--   Maximum Poisson cell error vanishes under diffusion scaling
-- statement:
--   Maximum Poisson cell error vanishes under diffusion scaling.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.poissonMeshErrorVanishes {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (C : ℕ → Ω → ℝ) (hC : ∀ i, Measurable (C i))
    (M : ℝ) (hM : 0 ≤ M)
    (hExp : ∀ i, Integrable (fun ω => Real.exp (C i ω)) P ∧ (∫ ω, Real.exp (C i ω) ∂P) ≤ M)
    (T : ℕ) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n : ℕ => P {ω | ∃ i < n^2*T+1, ε*(n:ℝ) ≤ C i ω}) atTop (𝓝 0)  := by sorry
