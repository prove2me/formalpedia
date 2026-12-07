-- Prove2me | Theorems.hex_65.hex_0c.Thm_Kyprianou_Ch10_LampertiRepair_normalized_splice_live_readout
-- name    : Kyprianou.Ch10.LampertiRepair.normalized_splice_live_readout
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T16:48:07.981476+00:00
-- url     : https://prove2.me/theorems/650c9e92-a092-55f7-965d-a9830c038a38
-- title:
--   The live normalized splice has the original coordinate readout
-- statement:
--   Preserve the live sample values up to the exact terminal clock and use the fresh copy only after a zero endpoint.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Instances.ENNReal.Lemmas
open MeasureTheory Set Filter Kyprianou.Ch10
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.normalized_splice_live_readout (V : Time → Mass) (X : Time → ℝ)
    (L L₀ ζ : Mass) (Z : Bool)
    (hCl : L₀ = if Z then L else ⊤)
    (hPre : ∀ t : Time, (t : Mass) < L → V t ≠ ⊤)
    (hPost : ∀ t : Time, L ≤ (t : Mass) → V t = if Z then 0 else ⊤)
    (hV0 : 0 < V 0 ∧ V 0 < ⊤) (hX0 : X 0 = 0) (hζ : 0 < ζ) :
    let W (t : Time) :=
      if L₀ < (t : Mass) then
        if ((t - L₀.toNNReal : Time) : Mass) < ζ then (X (t-L₀.toNNReal),0)
        else ((0,1) : ℝ × ℝ)
      else if V t = ⊤ then (0,1) else ((V t).toReal,0)
    let C := if Z then L + ζ else L
    (Z = false → C = L) ∧ L ≤ C ∧
    (Z = true → L ≠ ⊤ → 0 < L ∧ L < C) ∧ 0 < C ∧
    (∀ t : Time, (t : Mass) < C →
      (W t).1 = if Z = true ∧ L ≤ (t : Mass) then X (t-L.toNNReal) else (V t).toReal) ∧
    (∀ t : Time, (W t).2 ≠ 0 ↔ C ≤ (t : Mass)) ∧
    (∀ t : Time, W t = if (t : Mass) < C then ((W t).1,0) else (0,1)) := by
  sorry
