-- Prove2me | Theorems.hex_ca.hex_49.Thm_Noba2021_Bridges_densityCompactLipschitz
-- name    : Noba2021.Bridges.densityCompactLipschitz
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T17:23:31.27229+00:00
-- url     : https://prove2.me/theorems/ca491023-e76e-5293-b7f8-a6a2d06e6038
-- title:
--   Compact Lipschitz bound for a locally bounded derivative density
-- statement:
--   Integrate the essentially bounded density over any subinterval of a compact interval in the positive half-line.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_d8.hex_dd.Thm_Noba2021_Bridges_compactLocalDensityBound
import Mathlib
open MeasureTheory Set Noba2021
set_option autoImplicit false

theorem Noba2021.Bridges.densityCompactLipschitz (d e : ℝ → ℝ) (hd : DensityOn d e (Ioi 0))
    (l u : ℝ) (hl : 0 < l) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Icc l u, ∀ y ∈ Icc l u,
      |d y-d x| ≤ C*|y-x| := by sorry
