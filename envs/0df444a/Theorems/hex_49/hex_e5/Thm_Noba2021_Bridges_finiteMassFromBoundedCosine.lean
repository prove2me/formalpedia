-- Prove2me | Theorems.hex_49.hex_e5.Thm_Noba2021_Bridges_finiteMassFromBoundedCosine
-- name    : Noba2021.Bridges.finiteMassFromBoundedCosine
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T14:53:57.700865+00:00
-- url     : https://prove2.me/theorems/49e5ea35-fbf8-5d55-a99a-5ed9e3c26ca1
-- title:
--   A bounded cosine transform deficit forces finite jump mass
-- statement:
--   Average over growing frequency windows and apply Fatou.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Theorems.hex_f5.hex_65.Thm_Noba2021_Bridges_cosineAverageTendstoOne
import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.finiteMassFromBoundedCosine (ν : Measure ℝ) [SFinite ν] (h0 : ν {0} = 0)
    (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ t : ℝ, Integrable (fun z : ℝ => 1-Real.cos (t*z)) ν)
    (hB : ∀ t : ℝ, (∫ z, 1-Real.cos (t*z) ∂ν) ≤ C) :
    ν univ ≤ ENNReal.ofReal C := by sorry
