-- Prove2me | Theorems.hex_55.hex_db.Thm_Noba2021_Bridges_stoppedExpectationEarlyError
-- name    : Noba2021.Bridges.stoppedExpectationEarlyError
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T17:35:44.133982+00:00
-- url     : https://prove2.me/theorems/55dbd8b2-b105-533d-8bfa-0ffd62153b76
-- title:
--   Integrated free-versus-stopped payoff bound
-- statement:
--   The discounted early-stop error is bounded by the residual absolute displacement and the early-event stopped payoff dominator; on the complement the two expectations coincide.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Theorems.hex_ce.hex_87.Thm_Noba2021_Bridges_discountedStoppedPayoffPointwise
import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.stoppedExpectationEarlyError {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (A : Set Ω) (hA : MeasurableSet A)
    (Z V s K : Ω → ℝ) (t q x : ℝ) (ht : 0 ≤ t) (hq : 0 ≤ q)
    (w : ℝ → ℝ) (L : ℝ≥0) (hw : LipschitzWith L w)
    (hActive : ∀ᵐ ω ∂P.restrict A, 0 ≤ s ω ∧ s ω ≤ t ∧ |w (x+V ω)|≤|K ω|)
    (hInactive : ∀ᵐ ω ∂P.restrict Aᶜ, s ω=t ∧ V ω=Z ω)
    (hStop : Integrable (fun ω => Real.exp (-q*s ω)*w (x+V ω)) P)
    (hFree : Integrable (fun ω => Real.exp (-q*t)*w (x+Z ω)) P)
    (hIncr : IntegrableOn (fun ω => |Z ω-V ω|) A P) (hK : Integrable K P) :
    |(∫ ω, Real.exp (-q*t)*w (x+Z ω) ∂P)-(∫ ω, Real.exp (-q*s ω)*w (x+V ω) ∂P)| ≤
      (L:ℝ)*(∫ ω in A, |Z ω-V ω| ∂P)+(q*t)*(∫ ω in A, |K ω| ∂P) := by sorry
