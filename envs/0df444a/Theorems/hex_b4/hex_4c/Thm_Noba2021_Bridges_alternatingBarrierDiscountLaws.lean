-- Prove2me | Theorems.hex_b4.hex_4c.Thm_Noba2021_Bridges_alternatingBarrierDiscountLaws
-- name    : Noba2021.Bridges.alternatingBarrierDiscountLaws
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:36:55.656684+00:00
-- url     : https://prove2.me/theorems/b44cf4f5-099a-5378-b5d1-b0e818dae1d9
-- title:
--   Alternating reflected passage times have the exact renewal discount factors
-- statement:
--   Construct successive stopped clocks using both signs of the original path and apply the factorization at each finite anchor.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_07.hex_58.Thm_Noba2021_Bridges_signedRestartDrawdownRenewal
import Theorems.hex_1b.hex_f3.Thm_Noba2021_Bridges_lowerReflectedUpperStopping
import Theorems.hex_db.hex_7f.Thm_Noba2021_Bridges_runningSupForCadlag
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.alternatingBarrierDiscountLaws {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (q a x : ℝ) (hq : 0 < q) (ha : 0 < a) :
    let A (p : ℝ≥0 → ℝ) := firstAbove (fun t (_ : Unit) => LevyExtrema.SBA.runSup p t-p t) a ()
    ∃ U D : ℕ → Ω → WithTop ℝ≥0,
      (∀ n, IsStoppingTime F (U n) ∧ IsStoppingTime F (D n)) ∧ U 0 = firstAbove (lower M x) a ∧
      (∀ n, (∀ ω, U n ω = ⊤ → D n ω = ⊤) ∧ (∀ ω, D n ω = ⊤ → U (n+1) ω = ⊤) ∧
        (∀ᵐ ω ∂P, ∀ s : ℝ≥0, U n ω = (s:WithTop ℝ≥0) →
          let L : ℝ≥0∞ := A (fun u => M.X (s+u) ω-M.X s ω)
          (D n ω:ℝ≥0∞)=(s:ℝ≥0∞)+L) ∧
        (∀ᵐ ω ∂P, ∀ s : ℝ≥0, D n ω = (s:WithTop ℝ≥0) →
          let L : ℝ≥0∞ := A (fun u => -(M.X (s+u) ω-M.X s ω))
          (U (n+1) ω:ℝ≥0∞)=(s:ℝ≥0∞)+L) ∧
        (∫ ω, disc q (D n ω) ∂P) = nu M q a*(∫ ω, disc q (U n ω) ∂P) ∧
        (∫ ω, disc q (U (n+1) ω) ∂P) = nuX M q 0 a*(∫ ω, disc q (D n ω) ∂P)) := by sorry
