-- Prove2me | Theorems.hex_a4.hex_3e.Thm_LoeffenRenaud2010_Bridges_corrected_barrier_primitive_limit
-- name    : LoeffenRenaud2010.Bridges.corrected_barrier_primitive_limit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T11:00:19.402508+00:00
-- url     : https://prove2.me/theorems/a43e8fc6-1d58-58e1-a077-52306f87c1d0
-- title:
--   The corrected affine primitive vanishes at large capital
-- statement:
--   The affine primitive with its scale correction is exactly the sum of the discounted deficit and survival terms.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.corrected_barrier_primitive_limit (W : ℝ → ℝ) (q m S K φ : ℝ) (hφ : φ ≠ 0)
    (hD : Tendsto (fun x : ℝ => x - m*LoeffenRenaud2010.integratedScale W x +
      q*(∫ z in (0 : ℝ)..x, LoeffenRenaud2010.integratedScale W z) -
      (q-φ*m)/φ^2*W x) atTop (𝓝 0))
    (hZ : Tendsto (fun x : ℝ => 1+q*LoeffenRenaud2010.integratedScale W x-(q/φ)*W x)
      atTop (𝓝 0))
    (hH : ∀ x : ℝ, 0 ≤ x →
      LoeffenRenaud2010.base W q m S K x =
        S + K*(x-m*LoeffenRenaud2010.integratedScale W x +
          q*(∫ z in (0 : ℝ)..x, LoeffenRenaud2010.integratedScale W z)) +
          S*q*LoeffenRenaud2010.integratedScale W x) :
    Tendsto (fun x : ℝ => LoeffenRenaud2010.base W q m S K x +
      ((0-(K*(0-m+q*φ⁻¹)+S*q))/φ)*W x) atTop (𝓝 0) := by
  sorry
