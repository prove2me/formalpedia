-- Prove2me | Theorems.hex_74.hex_be.Thm_Mata2024_Bridges_finiteMassFromCosineExponent
-- name    : Mata2024.Bridges.finiteMassFromCosineExponent
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:45:17.933232+00:00
-- url     : https://prove2.me/theorems/74be5fc6-f7f6-5a74-8cda-af0300a2b1e1
-- title:
--   FiniteMassFromCosineExponent
-- statement:
--   Tonelli and Fatou recover the full finite Lévy measure mass from the bounded cosine exponent.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.finiteMassFromCosineExponent (ν : Measure ℝ) [SFinite ν] (hν : ν {0}=0) (B : ℝ)
    (hB : ∀ ξ : ℝ, (∫⁻ z,ENNReal.ofReal (1-Real.cos (ξ*z)) ∂ν) ≤ ENNReal.ofReal B) :
    ν univ ≤ ENNReal.ofReal B := by sorry
