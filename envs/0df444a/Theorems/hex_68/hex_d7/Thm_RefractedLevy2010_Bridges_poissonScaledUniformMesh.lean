-- Prove2me | Theorems.hex_68.hex_d7.Thm_RefractedLevy2010_Bridges_poissonScaledUniformMesh
-- name    : RefractedLevy2010.Bridges.poissonScaledUniformMesh
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T14:41:39.097037+00:00
-- url     : https://prove2.me/theorems/68d7c577-4c88-5d42-899c-6f69b01bc822
-- title:
--   True centered Poisson paths are compact-close to their interpolants
-- statement:
--   True centered Poisson paths are compact-close to their interpolants.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_ce.hex_24.Def_BellWilliams2001_ThresholdPolicy_Paths
import Definitions.hex_aa.hex_8d.Def_ManyServerQED_Scheduling_Model

open MeasureTheory ProbabilityTheory Set Filter
open BellWilliams2001.ThresholdPolicy
open scoped ENNReal NNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.poissonScaledUniformMesh {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → ℝ → ℝ) (hN : ManyServerQED.Scheduling.IsPoissonProcess P N 1) :
    let Z (n : ℕ) (ω : Ω) (t : ℝ) (_ : Fin 1) :=
      (N ω ((n:ℝ)^2*t)-(n:ℝ)^2*t)/(n:ℝ)
    let L (n : ℕ) (ω : Ω) (t : ℝ) (_ : Fin 1) :=
      let u := (n:ℝ)^2*t
      let k : ℝ := (⌊u⌋₊ : ℕ)
      let s := u-k
      ((1-s)*(N ω k-k)+s*(N ω (k+1)-(k+1)))/(n:ℝ)
    ∀ t : ℝ, 0 ≤ t → ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => P {ω | ENNReal.ofReal ε < supDist (Z n ω) (L n ω) t}) atTop (𝓝 0)  := by sorry
