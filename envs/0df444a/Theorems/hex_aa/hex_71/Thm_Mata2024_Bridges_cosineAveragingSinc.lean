-- Prove2me | Theorems.hex_aa.hex_71.Thm_Mata2024_Bridges_cosineAveragingSinc
-- name    : Mata2024.Bridges.cosineAveragingSinc
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T17:56:38.368123+00:00
-- url     : https://prove2.me/theorems/aa718882-0e08-5130-98f1-124472ea1a2c
-- title:
--   CosineAveragingSinc
-- statement:
--   Averaging the nonnegative cosine residual gives the sinc kernel.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.cosineAveragingSinc (z : ℝ) :
    (∫⁻ t in Ioc (0:ℝ) 1, ENNReal.ofReal (1-Real.cos (t*z)) ∂volume) =
      ENNReal.ofReal (1-Real.sinc z) := by sorry
