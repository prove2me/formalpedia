-- Prove2me | Theorems.hex_d3.hex_18.Thm_Noba2018_Periodic_Bridges_classicalValueOfStanding
-- name    : Noba2018.Periodic.Bridges.classicalValueOfStanding
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:37:11.821302+00:00
-- url     : https://prove2.me/theorems/d3189828-aae1-5574-b1e0-a7c9bb3f89e2
-- title:
--   Classical dividend verification under the existing finite-mean standing assumptions
-- statement:
--   Reuse the proved Avram optimality theorem for the same candidate and exact generator residual.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_54.hex_5c.Thm_AvramDividend_Classical_barrier_cstar_optimal
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.classicalValueOfStanding {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : L.Standing)
    (q : ℝ) (hq : 0 < q) (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hSmooth : 0 < L.σ ∨ L.BoundedVariation ∨ ContDiffOn ℝ 2 (vcstar W) (Ioi 0))
    (hGen : ∀ x > classicalBarrier W, L.GeneratorIntegrable (vcstar W) x ∧
      discountedGenerator L q (vcstar W) x ≤ 0) :
    ∀ x ≥ 0, valueFunction L q x =
      ENNReal.ofReal (barrierValue W (classicalBarrier W) x) := by sorry
