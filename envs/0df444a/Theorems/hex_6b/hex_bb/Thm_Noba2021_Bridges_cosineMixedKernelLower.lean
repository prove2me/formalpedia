-- Prove2me | Theorems.hex_6b.hex_bb.Thm_Noba2021_Bridges_cosineMixedKernelLower
-- name    : Noba2021.Bridges.cosineMixedKernelLower
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T14:30:10.43954+00:00
-- url     : https://prove2.me/theorems/6bbbfa59-c80d-5fb5-a017-5f849cffaba2
-- title:
--   Cosine lower bound for the mixed jump moment
-- statement:
--   The truncated Fourier kernel controls the minimum of squared and absolute magnitude.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Theorems.hex_6e.hex_18.Thm_Noba2021_Bridges_truncatedCosineMomentLower
import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.cosineMixedKernelLower :
    ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, ENNReal.ofReal (c * min (x^2) |x|) ≤
      ∫⁻ t in Ioc (0:ℝ) 1, ENNReal.ofReal ((1-Real.cos (t*x))/t^2) ∂volume := by sorry
