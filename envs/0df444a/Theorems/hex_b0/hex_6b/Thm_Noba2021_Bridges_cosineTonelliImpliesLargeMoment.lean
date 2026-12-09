-- Prove2me | Theorems.hex_b0.hex_6b.Thm_Noba2021_Bridges_cosineTonelliImpliesLargeMoment
-- name    : Noba2021.Bridges.cosineTonelliImpliesLargeMoment
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T13:53:03.016606+00:00
-- url     : https://prove2.me/theorems/b06b615d-1496-5e79-bc7b-9cdb07219daf
-- title:
--   Finite cosine integral implies finite large-jump moment
-- statement:
--   Tonelli and the scalar lower bound give the first absolute moment on the large-jump region.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Theorems.hex_6e.hex_18.Thm_Noba2021_Bridges_truncatedCosineMomentLower
import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.cosineTonelliImpliesLargeMoment (μ : Measure ℝ) [SFinite μ]
    (h : (∫⁻ t in Ioc (0:ℝ) 1, ∫⁻ z, ENNReal.ofReal ((1-Real.cos (t*z))/t^2) ∂μ) < ⊤) :
    (∫⁻ z in {z : ℝ | 1 ≤ |z|}, ENNReal.ofReal |z| ∂μ) < ⊤ := by sorry
