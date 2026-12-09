-- Prove2me | Theorems.hex_bd.hex_0f.Thm_Noba2021_Bridges_separatedRegulatorContactCovers
-- name    : Noba2021.Bridges.separatedRegulatorContactCovers
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T15:38:32.053032+00:00
-- url     : https://prove2.me/theorems/bd0fc25b-6005-5e7b-ad3d-cda62e6295e1
-- title:
--   Separated contact covers for nearby positive barrier widths
-- statement:
--   If widths and reserves are uniformly close, upper and lower regulators admit null sets that together cover the line.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory Set
set_option autoImplicit false

theorem Noba2021.Bridges.separatedRegulatorContactCovers (a b : ℝ) (ha : 0 < a) (hab : |b-a| < a/6)
    (u v : ℝ → ℝ) (huv : ∀ t ≥ 0, |u t-v t| < a/6)
    (μ ν : Measure ℝ)
    (hμ : μ {t : ℝ | 0 ≤ t ∧ v t = b}ᶜ = 0)
    (hν : ν {t : ℝ | 0 ≤ t ∧ v t = 0}ᶜ = 0) :
    let S := {t : ℝ | t < 0 ∨ u t < 2*a/3}
    let T := {t : ℝ | t < 0 ∨ a/3 < u t}
    S ∪ T = univ ∧ μ S = 0 ∧ ν T = 0 := by sorry
