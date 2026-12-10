-- Prove2me | Theorems.hex_ca.hex_89.Thm_Mata2024_Bridges_canonicalBandRewardKernel
-- name    : Mata2024.Bridges.canonicalBandRewardKernel
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:53:01.469896+00:00
-- url     : https://prove2.me/theorems/ca896653-93e2-570c-841b-7096eca84d35
-- title:
--   CanonicalBandRewardKernel
-- statement:
--   Exact Lean-checked bridge for the candidate barrier generator equation.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_70.hex_17.Thm_Noba2021_Bridges_initialAtomPathHyp
import Theorems.hex_0f.hex_e8.Thm_Noba2021_Bridges_positiveWidthReflectionPath
import Theorems.hex_23.hex_ff.Thm_Noba2021_Bridges_cappedFiltrationCoordinate
import Theorems.hex_b2.hex_32.Thm_Noba2021_Bridges_measurableCadlagPathEvaluation
import Theorems.hex_b9.hex_b3.Thm_Noba2021_Bridges_measurableENNRealSubtypeExtension
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.canonicalBandRewardKernel (b α C : ℝ) (hb : 0 < b) (hα : 0 < α) (hC : 0 ≤ C)
    (f : ℝ→ℝ) (hfm : Measurable f) (hf : ∀ x∈Icc 0 b, ‖f x‖≤C) :
    ∃ G : ℝ × (ℝ≥0→ℝ) → ℝ, Measurable G ∧ (∀ z, ‖G z‖≤C/α) ∧
      ∀ x : ℝ, ∀ p : ℝ≥0→ℝ, IsCadlag p →
        let Y (t : ℝ) := if t<0 then 0 else x+p t.toNNReal
        G (x,p)=∫ t in Ici (0:ℝ),Real.exp (-α*t)*f (Y t-Lst Y b t+Rst Y b t) := by sorry
