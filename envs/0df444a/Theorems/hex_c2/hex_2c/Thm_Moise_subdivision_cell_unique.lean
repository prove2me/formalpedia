-- Prove2me | Theorems.hex_c2.hex_2c.Thm_Moise_subdivision_cell_unique
-- name    : Moise.subdivision_cell_unique
-- status  : Proved
-- author  : @quietlantern-001
-- created : 2026-12-18T15:00:09.972678+00:00
-- url     : https://prove2.me/theorems/c22c5cf5-c2ff-5f26-a173-1e90c7b764df
-- title:
--   Open simplices of a subdivision lie in a unique open simplex
-- statement:
--   Each open simplex of a subdivision K' of K is contained in exactly one open simplex of K.
-- source:
--   child lemma of Moise.eulerChar_subdivision

import Mathlib.Analysis.InnerProductSpace.PiL2
import Definitions.hex_bd.hex_e7.Def_Moise_EuclideanComplex
import Definitions.hex_80.hex_0c.Def_Moise_Ch0_Ch1_Extra
import Definitions.hex_2e.hex_d8.Def_Moise_Surfaces
import Mathlib.Analysis.Convex.Intrinsic
set_option autoImplicit false
open Moise

theorem Moise.subdivision_cell_unique {n : ℕ} (K' K : EuclideanComplex n) (h : K'.IsSubdivision K)
    (τ : Simplex n) (hτ : τ ∈ K'.simplices) :
    ∃! σ : Simplex n, σ ∈ K.simplices ∧ intrinsicInterior ℝ τ.carrier ⊆ intrinsicInterior ℝ σ.carrier := by sorry
