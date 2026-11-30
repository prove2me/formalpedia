-- Prove2me | Theorems.hex_95.hex_c8.Thm_Gleason_sphereInf_le
-- name    : Gleason.sphereInf_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:10:29.926008+00:00
-- url     : https://prove2.me/theorems/95c82696-48fe-59ec-ad45-14920e3fc244
-- title:
--   Gleason: sphere Inf le
-- statement:
--   The Gleason construction uses the sphere Inf le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Sphere.lean#L309-L311
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Sphere.lean#L309-L311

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

theorem Gleason.sphereInf_le {m : ℝ} (hm : ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 → m ≤ f u)
    {s : EuclideanSpace ℝ (Fin 3)} (hs : ‖s‖ = 1) : sphereInf f ≤ f s := by sorry
