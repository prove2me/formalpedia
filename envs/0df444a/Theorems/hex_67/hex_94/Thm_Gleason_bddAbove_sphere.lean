-- Prove2me | Theorems.hex_67.hex_94.Thm_Gleason_bddAbove_sphere
-- name    : Gleason.bddAbove_sphere
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:08:51.630309+00:00
-- url     : https://prove2.me/theorems/6794aa4a-12d7-4bef-9bbb-e7b0a15e705a
-- title:
--   Gleason: bdd Above sphere
-- statement:
--   The Gleason construction uses the bdd Above sphere property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Sphere.lean#L287-L291
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Sphere.lean#L287-L291

module
public import Definitions.hex_3c.hex_e6.Def_GleasonFinite_Gleason_ProjectionPackage
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Definitions.hex_9d.hex_54.Def_GleasonFinite_Gleason_Sphere
set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped Matrix InnerProductSpace
open Gleason
variable {f : EuclideanSpace ℝ (Fin 3) → ℝ}

theorem Gleason.bddAbove_sphere {M : ℝ} (hM : ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 → f u ≤ M) :
    BddAbove (f '' Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by sorry
