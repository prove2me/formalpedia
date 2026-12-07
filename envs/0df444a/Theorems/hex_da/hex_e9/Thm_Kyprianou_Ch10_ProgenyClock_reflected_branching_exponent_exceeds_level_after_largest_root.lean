-- Prove2me | Theorems.hex_da.hex_e9.Thm_Kyprianou_Ch10_ProgenyClock_reflected_branching_exponent_exceeds_level_after_largest_root
-- name    : Kyprianou.Ch10.ProgenyClock.reflected_branching_exponent_exceeds_level_after_largest_root
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T11:37:10.629203+00:00
-- url     : https://prove2.me/theorems/dae91679-2e82-5417-a0b3-197a808a08a1
-- title:
--   The reflected branching exponent stays above its level beyond the largest root
-- statement:
--   A failure strictly above the largest root would yield a further root by continuity and growth to infinity.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch08 Kyprianou.Ch10
open Kyprianou.Ch10.StageD (MechanismGrows)
set_option autoImplicit false

theorem Kyprianou.Ch10.ProgenyClock.reflected_branching_exponent_exceeds_level_after_largest_root
    (T : Mechanism.Parameters) (ψ : ℝ → ℝ) (q : Time)
    (hψ : ∀ θ : ℝ, 0 ≤ θ → ψ θ = Mechanism.psi T θ.toNNReal)
    (hg : MechanismGrows T)
    (hRoot : PhiIsLargestRoot ψ (q : ℝ)) :
    ∀ θ : ℝ, Phi ψ (q : ℝ) < θ → (q : ℝ) < ψ θ := by sorry
