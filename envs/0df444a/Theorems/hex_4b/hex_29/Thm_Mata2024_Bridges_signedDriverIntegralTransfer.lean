-- Prove2me | Theorems.hex_4b.hex_29.Thm_Mata2024_Bridges_signedDriverIntegralTransfer
-- name    : Mata2024.Bridges.signedDriverIntegralTransfer
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:29:48.548824+00:00
-- url     : https://prove2.me/theorems/4b29c04b-3805-5b2f-a795-cffe94cda2df
-- title:
--   SignedDriverIntegralTransfer
-- statement:
--   Exact Lean-checked bridge used in one-sided reflected occupation regularity.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory
open scoped NNReal
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.signedDriverIntegralTransfer {Ω Λ Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace Ξ]
    (P : Measure Ω) (Q : Measure Λ) (R : Measure Ξ)
    (X : Ω→(ℝ≥0→ℝ)) (Y : Λ→(ℝ≥0→ℝ)) (J : Ξ→(ℝ≥0→ℝ))
    (hX : Measurable X) (hY : Measurable Y) (hJ : Measurable J)
    (e : ℝ) (he : e*e=1)
    (hLaw : P.map (fun ω t => e*X ω t)=(Q.prod R).map (fun p : Λ×Ξ => fun t => Y p.1 t+J p.2 t))
    (A : (ℝ≥0→ℝ)→ℝ) (hA : Measurable A) :
    (∫ ω,A (X ω) ∂P) = ∫ p : Λ×Ξ,A (fun t => e*(Y p.1 t+J p.2 t)) ∂Q.prod R := by sorry
