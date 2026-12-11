-- Prove2me | Theorems.hex_73.hex_4c.Thm_Mata2024_Bridges_discountedLevyLevelOccupationFinite
-- name    : Mata2024.Bridges.discountedLevyLevelOccupationFinite
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:50:58.419982+00:00
-- url     : https://prove2.me/theorems/734c0776-427f-5659-abe0-d976fe859d5d
-- title:
--   Discounted Levy Level Occupation Finite
-- statement:
--   Discounted Levy Level Occupation Finite. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Noba2021
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.discountedLevyLevelOccupationFinite {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F)
    (hM : Integrable (M.X 1) P) (q : ℝ) (hq : 0 < q)
    (G : Ω×ℝ≥0→ℝ) (hmG : Measurable G)
    (hG : ∀ᵐ ω ∂P, ∀ t, G (ω,t) = M.X t ω) :
    Integrable (fun z : Ω×ℝ => Real.exp (-q*z.2)*G (z.1,z.2.toNNReal))
      (P.prod (volume.restrict (Ici (0:ℝ)))) := by sorry
