-- Prove2me | Theorems.hex_bd.hex_22.Thm_Kyprianou_Ch10_ProgenyClock_continuous_q_scale_matches_reflected_chapter_eight
-- name    : Kyprianou.Ch10.ProgenyClock.continuous_q_scale_matches_reflected_chapter_eight
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T11:36:37.049704+00:00
-- url     : https://prove2.me/theorems/bd221e5a-145c-52e8-a932-0a098697f681
-- title:
--   A continuous branching q-scale agrees with the reflected Chapter 8 scale
-- statement:
--   On the range above the largest root, the Laplace transforms agree and are integrable. Uniqueness and continuity give nonnegative pointwise equality.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch08 Kyprianou.Ch10
open Kyprianou.Ch10.StageD (MechanismGrows IsScaleFunction)

theorem Kyprianou.Ch10.ProgenyClock.continuous_q_scale_matches_reflected_chapter_eight
    (T : Mechanism.Parameters) (ψ V : ℝ → ℝ) (q : Time)
    (hψ : ∀ θ : ℝ, 0 ≤ θ → ψ θ = Mechanism.psi T (Real.toNNReal θ))
    (hPos : ∀ θ : ℝ, Phi ψ (q : ℝ) < θ → (q : ℝ) < ψ θ)
    (hV : IsQScale ψ (q : ℝ) V) (W : Time → ℝ) (hW : IsScaleFunction T q W)
    (hCont : Continuous W) :
    ∀ y : ℝ, 0 ≤ y → V y = W (Real.toNNReal y) := by sorry
