-- Prove2me | Theorems.hex_82.hex_77.Thm_Kyprianou_Ch10_Exercise102Repair_actual_reflected_chapter_eight_model
-- name    : Kyprianou.Ch10.Exercise102Repair.actual_reflected_chapter_eight_model
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T23:40:59.565465+00:00
-- url     : https://prove2.me/theorems/8277cfab-e0f4-5d81-bc2d-55fc3389c20c
-- title:
--   Reflection of the original Chapter 10 driver gives a Chapter 8 model
-- statement:
--   Reflect on the same probability space. Growth of the mechanism excludes negative subordinators, and equality of the original Laplace exponents identifies the source scale family.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Mathlib.MeasureTheory.Integral.Bochner.Basic

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10 Kyprianou.Ch08 Kyprianou.Ch08.StageB
open Kyprianou.Ch10.StageD (MechanismGrows)

theorem Kyprianou.Ch10.Exercise102Repair.actual_reflected_chapter_eight_model {Ω : Type} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (T : Mechanism.Parameters) (hX : Levy.HasLevyLaw X)
    (hJ : Measurable (fun p : Time × Ω => X.path p.1 p.2))
    (hL : HasKilledLaplaceExponent X (fun _ : Ω => (⊤ : Mass)) T)
    (hk : T.killing = 0) (hg : MechanismGrows T) (x : ℝ)
    [IsProbabilityMeasure (X.law x)] :
    ∃ (D : SpectrallyNegativeModel Ω (X.law x)) (ψ : ℝ → ℝ) (W : ℝ → ℝ → ℝ),
      (∀ t w, D.X t w = X.path 0 w - X.path t w) ∧
      IsLaplaceExponent (SpectrallyNegativeModel.toData (X.law x) D) ψ ∧
      HasSourceScaleFamily ψ W ∧
      (∀ θ : ℝ, 0 ≤ θ → ψ θ = Mechanism.psi T (Real.toNNReal θ)) := by sorry
