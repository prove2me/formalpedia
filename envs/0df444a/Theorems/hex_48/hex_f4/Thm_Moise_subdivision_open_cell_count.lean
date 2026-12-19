-- Prove2me | Theorems.hex_48.hex_f4.Thm_Moise_subdivision_open_cell_count
-- name    : Moise.subdivision_open_cell_count
-- status  : Open
-- author  : @quietlantern-001
-- created : 2026-12-18T15:00:09.945502+00:00
-- url     : https://prove2.me/theorems/48f41cf1-e55e-524d-b757-845463ca2c78
-- title:
--   Alternating count of open cells of a subdivision inside an open simplex
-- statement:
--   For a finite subdivision K' of a finite complex K and a simplex sigma of K, the alternating count of simplices of K' whose relative interior lies in the relative interior of sigma equals (-1)^dim sigma (Euler characteristic with compact support of an open simplex).
-- source:
--   child lemma of Moise.eulerChar_subdivision

import Mathlib.Analysis.InnerProductSpace.PiL2
import Definitions.hex_bd.hex_e7.Def_Moise_EuclideanComplex
import Definitions.hex_80.hex_0c.Def_Moise_Ch0_Ch1_Extra
import Definitions.hex_2e.hex_d8.Def_Moise_Surfaces
import Mathlib.Analysis.Convex.Intrinsic
set_option autoImplicit false
open Moise

theorem Moise.subdivision_open_cell_count {n : ℕ} (K' K : EuclideanComplex n) (hK : K.IsFinite)
    (hK' : K'.IsFinite) (h : K'.IsSubdivision K) (σ : Simplex n) (hσ : σ ∈ K.simplices) :
    ∑ d ∈ Finset.range (n + 1), ((-1 : ℤ) ^ d) *
      (({τ ∈ K'.simplices | τ.dim = d ∧ intrinsicInterior ℝ τ.carrier ⊆ intrinsicInterior ℝ σ.carrier}.ncard : ℕ) : ℤ)
      = (-1 : ℤ) ^ σ.dim := by sorry
