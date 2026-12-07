-- Prove2me | Theorems.hex_ac.hex_56.Thm_Kyprianou_Ch10_LampertiRepair_actual_spliced_cemetery_ray
-- name    : Kyprianou.Ch10.LampertiRepair.actual_spliced_cemetery_ray
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T16:48:50.990046+00:00
-- url     : https://prove2.me/theorems/ac56e28b-892a-588b-a481-25e9fe2a921e
-- title:
--   The actual spliced path has an exact cemetery ray
-- statement:
--   After killing the cemetery persists; at a zero splice the residual clock adds to the splice time.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.actual_spliced_cemetery_ray (V : Time → Mass) (X : Time → ℝ)
    (L L₀ ζ : Mass) (Z : Bool)
    (hCl : L₀ = if Z then L else ⊤)
    (hPre : ∀ t : Time, (t : Mass) < L → V t ≠ ⊤)
    (hPost : ∀ t : Time, L ≤ (t : Mass) → V t = if Z then 0 else ⊤)
    (hζ : 0 < ζ) :
    let W (t : Time) :=
      if L₀ < (t : Mass) then
        if ((t - L₀.toNNReal : Time) : Mass) < ζ then (X (t-L₀.toNNReal),0)
        else ((0,1) : ℝ × ℝ)
      else if V t = ⊤ then (0,1) else ((V t).toReal,0)
    let C := if Z then L + ζ else L
    (∀ t : Time, (W t).2 ≠ 0 ↔ C ≤ (t : Mass)) ∧
    ∀ t : Time, C ≤ (t : Mass) → W t = (0,1) := by
  sorry
