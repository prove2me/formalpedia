-- Prove2me | Theorems.hex_7a.hex_ed.Thm_DeGiorgi_john_nirenberg_iteration_rpow_bound
-- name    : DeGiorgi.john_nirenberg_iteration_rpow_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T16:11:44.815484+00:00
-- url     : https://prove2.me/theorems/7aed29ac-844f-51d8-aed7-524a97d690ed
-- title:
--   De Giorgi: john nirenberg iteration rpow bound
-- statement:
--   Exponential domination for the discrete John-Nirenberg iteration.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Oscillation/BMO.lean#L138-L154
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Oscillation/BMO.lean#L138-L154

import Definitions.hex_ff.hex_2f.Def_DeGiorgi_Common
import Definitions.hex_08.hex_57.Def_DeGiorgi_Oscillation_BMO
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology
open DeGiorgi
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem DeGiorgi.john_nirenberg_iteration_rpow_bound (θ lam A : ℝ) (hθ_pos : 0 < θ) (hθ_lt : θ < 1)
    (k : ℕ) (hk : (↑k : ℝ) ≥ lam / A - 1) :
    ENNReal.ofReal (θ ^ k) ≤
      ENNReal.ofReal (1 / θ) * ENNReal.ofReal (Real.exp (-lam * (-Real.log θ / A))) := by sorry
