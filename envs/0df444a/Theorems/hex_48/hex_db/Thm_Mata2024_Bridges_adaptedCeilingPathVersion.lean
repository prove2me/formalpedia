-- Prove2me | Theorems.hex_48.hex_db.Thm_Mata2024_Bridges_adaptedCeilingPathVersion
-- name    : Mata2024.Bridges.adaptedCeilingPathVersion
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:34:12.593196+00:00
-- url     : https://prove2.me/theorems/48dbc7e9-cfd5-526b-be53-ee4fc1b291f3
-- title:
--   Adapted Ceiling Path Version
-- statement:
--   Adapted Ceiling Path Version. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Theorems.hex_5c.hex_6d.Thm_AvramDividend_Classical_dyadic_ceiling_nnreal_tendsto
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.adaptedCeilingPathVersion {Ω : Type} [mΩ : MeasurableSpace Ω] (F : Filtration ℝ≥0 mΩ) [F.IsRightContinuous]
    (A : ℝ≥0→Ω→ℝ) (hA : Adapted F A) :
    let d (k : ℕ) (t : ℝ≥0) := (Nat.ceil ((t:ℝ)*(2:ℝ)^k):ℝ≥0)/(2:ℝ≥0)^k
    let B (t : ℝ≥0) (ω : Ω) := limUnder atTop (fun k => A (d k t) ω)
    Adapted F B ∧ ∀ (ω : Ω) (t : ℝ≥0),
      ContinuousWithinAt (fun s => A s ω) (Ici t) t → B t ω = A t ω := by sorry
