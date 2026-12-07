-- Prove2me | Theorems.hex_57.hex_dc.Thm_Kyprianou_Ch10_Grey_finite_mesh_product_is_discount
-- name    : Kyprianou.Ch10.Grey.finite_mesh_product_is_discount
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T15:49:08.030849+00:00
-- url     : https://prove2.me/theorems/57dc35c1-3fdc-56d8-b567-5b81ab1c475a
-- title:
--   A finite product of positive Laplace factors is the discount of the sampled sum
-- statement:
--   The exponential multiplication rule extends to infinity, including a single infinite sample when the discount is positive.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal BigOperators Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.finite_mesh_product_is_discount {ι : Type*} (A : Finset ι) (δ : Time) (hδ : 0 < δ) (z : ι → Mass) :
    (∏ i ∈ A, expNegMass δ (z i)) =
      Immigration.expNegExtended ((δ : Mass) * ∑ i ∈ A, z i) := by sorry
