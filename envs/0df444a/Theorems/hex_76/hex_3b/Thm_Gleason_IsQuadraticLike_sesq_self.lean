-- Prove2me | Theorems.hex_76.hex_3b.Thm_Gleason_IsQuadraticLike_sesq_self
-- name    : Gleason.IsQuadraticLike.sesq_self
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:20:08.590175+00:00
-- url     : https://prove2.me/theorems/763b4d46-f087-48c6-8b3c-098cf74c4e56
-- title:
--   Is Quadratic Like: sesq self
-- statement:
--   **`sesq` restricts to `q` on the diagonal:** `sesq q v v = q v`. The diagonal value is
--   `polar q v v = 4 q v` (degree-2 homogeneity at `2`), and the imaginary term vanishes:
--   `q (v − i·v) = q (v + i·v)` (unit phase `−i`). Both steps are the same witness,
--   `IsQuadraticLike.smul` (`q (c • v) = ‖c‖² q v`): at `c = 2` it gives the diagonal value, and at
--   `c = −i` it gives `‖−i‖² = 1`, collapsing the imaginary term.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Polarization.lean#L356-L370
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Polarization.lean#L356-L370

module
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Analysis.Complex.Basic
public import Definitions.hex_f2.hex_1b.Def_GleasonFinite_Gleason_Polarization
set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped ComplexConjugate
open Gleason
variable {N : ℕ}
open Gleason.IsQuadraticLike
variable {q : EuclideanSpace ℂ (Fin N) → ℝ} (hq : IsQuadraticLike q)
include hq

theorem Gleason.IsQuadraticLike.sesq_self (v : EuclideanSpace ℂ (Fin N)) : sesq q v v = ((q v : ℝ) : ℂ) := by sorry
