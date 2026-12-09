-- Prove2me | Theorems.hex_62.hex_12.Thm_Noba2021_Bridges_finiteVerificationFromUniformStep
-- name    : Noba2021.Bridges.finiteVerificationFromUniformStep
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T17:24:55.199133+00:00
-- url     : https://prove2.me/theorems/6212db83-1f15-50ce-8c3e-cde4e6ec9f95
-- title:
--   Finite verification from an actual uniform one-step generator bound
-- statement:
--   Turn uniform small-time surplus estimates into the stopped reserve grid inequality and pass to the finite-horizon cash value.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_ff.hex_8d.Thm_Noba2021_Bridges_finiteVerificationFromEventualGrid
import Theorems.hex_78.hex_f7.Thm_Noba2021_Bridges_discountedMeshError
import Theorems.hex_55.hex_b5.Thm_Noba2021_Bridges_discountedStepFromUniformGenerator
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.finiteVerificationFromUniformStep {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Base M)
    (q x β : ℝ) (hq : 0 ≤ q) (hβ : 0 ≤ β) (π : Policy Ω) (hπ : Admissible M q x π)
    (w : ℝ → ℝ) (hw : Slopes w β) (T : ℝ≥0) (e : ℝ → ℝ)
    (he : ∀ t, 0 ≤ e t) (hErr : Tendsto e (𝓝[>] (0:ℝ)) (𝓝 0))
    (hStep : ∀ t : ℝ≥0, 0 < t → t ≤ 1 → ∀ y ≥ 0,
      (∫ ω, w (y+M.X t ω) ∂P)-w y ≤ (t:ℝ)*(q*w y+e t)) :
    let V (A : ℝ≥0 → Ω → ℝ) := ∫⁻ ω, ∫⁻ s in Icc (0:ℝ) (T:ℝ),
      ENNReal.ofReal (Real.exp (-q*s)) ∂(pathMeasure (fun u => A u ω)) ∂P
    V π.L < ⊤ ∧ V π.R < ⊤ ∧
      (V π.L).toReal-β*(V π.R).toReal + Real.exp (-q*(T:ℝ))*w 0 ≤ w x := by sorry
