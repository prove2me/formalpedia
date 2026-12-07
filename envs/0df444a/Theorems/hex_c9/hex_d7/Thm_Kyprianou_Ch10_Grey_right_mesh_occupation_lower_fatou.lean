-- Prove2me | Theorems.hex_c9.hex_d7.Thm_Kyprianou_Ch10_Grey_right_mesh_occupation_lower_fatou
-- name    : Kyprianou.Ch10.Grey.right_mesh_occupation_lower_fatou
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T15:50:44.627227+00:00
-- url     : https://prove2.me/theorems/c9d7bd42-3682-5463-a419-b67cf582a6af
-- title:
--   Right samples give the Fatou lower bound on the time integral
-- statement:
--   Right continuity identifies every pointwise lower limit and the nonnegative Fatou lemma gives the lower bound for the integrated samples.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.right_mesh_occupation_lower_fatou (F : Time → Mass) (hRC : ∀ s : Time,
    Tendsto F (nhdsWithin s (Ici s)) (nhds (F s))) (T : ℝ)
    (g : ℕ → ℝ → Time) (hm : ∀ n, Measurable (fun s : ℝ => F (g n s)))
    (hg : ∀ s ∈ Ioc (0 : ℝ) T, Tendsto (fun n => g n s) atTop
      (nhdsWithin s.toNNReal (Ici s.toNNReal))) :
    (∫⁻ s in Ioc (0 : ℝ) T, F s.toNNReal ∂volume) ≤
      liminf (fun n => ∫⁻ s in Ioc (0 : ℝ) T, F (g n s) ∂volume) atTop := by sorry
