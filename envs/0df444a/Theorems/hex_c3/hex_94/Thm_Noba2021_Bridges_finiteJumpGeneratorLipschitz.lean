-- Prove2me | Theorems.hex_c3.hex_94.Thm_Noba2021_Bridges_finiteJumpGeneratorLipschitz
-- name    : Noba2021.Bridges.finiteJumpGeneratorLipschitz
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T17:21:46.383894+00:00
-- url     : https://prove2.me/theorems/c394111e-d980-50de-924f-7c61911c1e65
-- title:
--   Finite-jump generator preserves a global Lipschitz estimate
-- statement:
--   The difference of two shifted payoff increments is at most twice the payoff slope times the state displacement, with coefficient the finite jump mass.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.finiteJumpGeneratorLipschitz (ν : Measure ℝ) [IsFiniteMeasure ν] (hν : Integrable (fun z : ℝ => z) ν)
    (w : ℝ → ℝ) (L : ℝ≥0) (hw : LipschitzWith L w) :
    let J (x : ℝ) := ∫ z, w (x+z)-w x ∂ν
    (∀ x, Integrable (fun z => w (x+z)-w x) ν) ∧
    LipschitzWith (2*L*(ν univ).toNNReal) J := by sorry
