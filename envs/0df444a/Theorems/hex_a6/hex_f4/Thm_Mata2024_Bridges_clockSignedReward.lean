-- Prove2me | Theorems.hex_a6.hex_f4.Thm_Mata2024_Bridges_clockSignedReward
-- name    : Mata2024.Bridges.clockSignedReward
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:06:15.599344+00:00
-- url     : https://prove2.me/theorems/a6f4110a-6cb2-5dc4-877d-25dcc67fc55e
-- title:
--   Signed terminal reward through exponential time integration
-- statement:
--   Signed terminal reward through exponential time integration. The statement preserves the exact path and measurability assumptions of the clock reduction.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Mata2024.Bridges.clockSignedReward {Ω U : Type} [MeasurableSpace Ω] [MeasurableSpace U]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → U) (T : Ω → ℝ≥0)
    (hX : Measurable X) (hT : Measurable T) (hI : IndepFun T X P)
    (q r : ℝ) (hr : 0 < r) (hLaw : P.map (fun ω => (T ω:ℝ)) = expMeasure r)
    (Y : ℝ≥0 → Ω → ℝ) (g : ℝ≥0×U → ℝ) (hg : Measurable g)
    (he : ∀ᵐ ω ∂P, ∀ t, Y t ω = g (t,X ω)) :
    ((∫⁻ ω, ENNReal.ofReal (Real.exp (-q*(T ω:ℝ))*Y (T ω) ω) ∂P) : EReal) -
      ((∫⁻ ω, ENNReal.ofReal (-(Real.exp (-q*(T ω:ℝ))*Y (T ω) ω)) ∂P) : EReal) =
    (r : EReal)*(((∫⁻ ω, (∫⁻ t in Ici (0:ℝ),
        ENNReal.ofReal (Real.exp (-(q+r)*t)*Y t.toNNReal ω)) ∂P) : EReal) -
      ((∫⁻ ω, (∫⁻ t in Ici (0:ℝ),
        ENNReal.ofReal (-(Real.exp (-(q+r)*t)*Y t.toNNReal ω))) ∂P) : EReal)) := by sorry
