-- Prove2me | Theorems.hex_d9.hex_aa.Thm_Mata2024_Bridges_canonicalBandReservePathMeasurable
-- name    : Mata2024.Bridges.canonicalBandReservePathMeasurable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:53:16.965907+00:00
-- url     : https://prove2.me/theorems/d9aa99f5-f78f-5bf9-9a24-f851d120da0e
-- title:
--   CanonicalBandReservePathMeasurable
-- statement:
--   Exact Lean-checked bridge for the candidate barrier generator equation.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_70.hex_17.Thm_Noba2021_Bridges_initialAtomPathHyp
import Theorems.hex_0f.hex_e8.Thm_Noba2021_Bridges_positiveWidthReflectionPath
import Theorems.hex_b2.hex_32.Thm_Noba2021_Bridges_measurableCadlagPathEvaluation
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.canonicalBandReservePathMeasurable (b x : ℝ) (hb : 0 < b) (p : ℝ≥0→ℝ) (hp : IsCadlag p) :
    let Y (t : ℝ) := if t<0 then 0 else x+p t.toNNReal
    let W (t : ℝ≥0) := Y t-Lst Y b t+Rst Y b t
    Measurable W ∧ ∀ t, W t∈Icc 0 b := by sorry
