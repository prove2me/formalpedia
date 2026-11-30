-- Prove2me | Theorems.hex_ca.hex_82.Thm_Gleason_sphereSup_le
-- name    : Gleason.sphereSup_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:10:42.01485+00:00
-- url     : https://prove2.me/theorems/ca82a6df-e395-410f-b53f-64d43bf73683
-- title:
--   Gleason: sphere Sup le
-- statement:
--   The Gleason construction uses the sphere Sup le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Sphere.lean#L303-L307
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Sphere.lean#L303-L307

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

theorem Gleason.sphereSup_le {M : ℝ} (hM : ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 → f u ≤ M) :
    sphereSup f ≤ M := by sorry
