-- Prove2me | Theorems.hex_8f.hex_89.Thm_Kyprianou_Ch10_Grey_dyadic_mesh_size_arithmetic
-- name    : Kyprianou.Ch10.Grey.dyadic_mesh_size_arithmetic
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T15:18:39.711254+00:00
-- url     : https://prove2.me/theorems/8f89cece-f08d-5972-bfac-1bb7f38a8459
-- title:
--   Dyadic meshes cover an integer horizon exactly
-- statement:
--   Choose the number of intervals as the integer horizon times the reciprocal dyadic mesh width.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Algebra.Order.Archimedean

set_option autoImplicit false
open Filter
open scoped NNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.dyadic_mesh_size_arithmetic (H : ℕ) (hH : 0 < H) :
    let h := fun m : ℕ => ((2 : Time)^m)⁻¹
    let n := fun m : ℕ => H*2^m-1
    (Tendsto h atTop (nhds 0)) ∧
      (∀ m, 0 < h m ∧ h m ≤ 1 ∧ n m+1 = H*2^m ∧
        ((n m+1 : ℕ) : Time) * h m = (H : Time)) := by sorry
