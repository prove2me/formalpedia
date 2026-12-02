-- Prove2me | Theorems.hex_76.hex_e5.Thm_Besicovitch_pairwise_disjoint_ball_of_add_le_dist
-- name    : Besicovitch.pairwise_disjoint_ball_of_add_le_dist
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:20:31.380727+00:00
-- url     : https://prove2.me/theorems/76e5b290-986d-552c-a3bc-d42a19649e71
-- title:
--   Besicovitch: pairwise disjoint ball of add le dist
-- statement:
--   Open balls satisfying the pairwise separation inequalities are pairwise disjoint.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Geometry/BallUnion.lean#L59-L64
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Geometry/BallUnion.lean#L59-L64

module
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Definitions.hex_36.hex_0d.Def_Besicovitch_Geometry_BallUnion
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Set
open Besicovitch
variable {X ι : Type*} [PseudoMetricSpace X]

theorem Besicovitch.pairwise_disjoint_ball_of_add_le_dist {support : Finset ι}
    (center : support → X) (radius : support → ℝ)
    (hsep : ∀ i j, i ≠ j → radius i + radius j ≤ dist (center i) (center j)) :
    Pairwise fun i j ↦
      Disjoint (Metric.ball (center i) (radius i)) (Metric.ball (center j) (radius j)) := by sorry
