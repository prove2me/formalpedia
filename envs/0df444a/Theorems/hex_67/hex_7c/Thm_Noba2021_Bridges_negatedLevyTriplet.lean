-- Prove2me | Theorems.hex_67.hex_7c.Thm_Noba2021_Bridges_negatedLevyTriplet
-- name    : Noba2021.Bridges.negatedLevyTriplet
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T14:48:16.224462+00:00
-- url     : https://prove2.me/theorems/677c4190-e486-5a5c-b725-308ab1d9cbb8
-- title:
--   Exact Lévy triplet under sign reversal
-- statement:
--   Push forward the jump measure by negation and preserve the Gaussian coefficient.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.negatedLevyTriplet {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ≥0 → Ω → ℝ) (b : ℝ) (σ : ℝ≥0) (ν : Measure ℝ)
    (hX : IsLevyKhintchineTriplet P X b σ ν) :
    IsLevyKhintchineTriplet P (fun t ω => -X t ω) (-b) σ
      (ν.map (fun z : ℝ => -z)) := by sorry
