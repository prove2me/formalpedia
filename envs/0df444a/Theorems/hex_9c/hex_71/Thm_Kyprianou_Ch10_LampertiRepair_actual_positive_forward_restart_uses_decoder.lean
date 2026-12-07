-- Prove2me | Theorems.hex_9c.hex_71.Thm_Kyprianou_Ch10_LampertiRepair_actual_positive_forward_restart_uses_decoder
-- name    : Kyprianou.Ch10.LampertiRepair.actual_positive_forward_restart_uses_decoder
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T16:22:27.422489+00:00
-- url     : https://prove2.me/theorems/9c71553c-4fd1-5e4f-bad2-f46e65141983
-- title:
--   Restart on the live forward process uses the same decoder
-- statement:
--   At a finite live time, the shifted reciprocal clock gives the original remaining population path.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch10

theorem Kyprianou.Ch10.LampertiRepair.actual_positive_forward_restart_uses_decoder {Ω : Type} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (hX : Levy.HasLevyLaw X) (kill : Ω → Mass) (w : Ω) (s : Time)
    (hm : Measurable (fun r : Time => X.path r w)) :
    let θ := Clock.inverse (Clock.reciprocal X.path w) (s : Mass)
    let τ := Levy.firstStrictNegative X.path w
    let a := θ.toNNReal
    let x := X.path a w
    let V := fun t => X.path a w - X.path (a+t) w
    let F (t : Time) (_ : Unit) := x - V t
    let k := kill w - θ
    (lampertiForward X kill w s ∈ Ioo (0 : Mass) ⊤ ↔
      θ ≠ ⊤ ∧ θ < τ ∧ 0 < x ∧ θ < kill w) ∧
    (lampertiForward X kill w s ∈ Ioo (0 : Mass) ⊤ →
      lampertiForward X kill w s = ENNReal.ofReal x ∧
      ∀ t : Time,
        let C := Clock.inverse (Clock.reciprocal F ()) (t : Mass)
        let l := Levy.firstStrictNegative F ()
        lampertiForward X kill w (s+t) =
          if k ≠ ⊤ ∧ k ≤ C then ⊤
          else if l ≠ ⊤ ∧ l ≤ C then 0
          else if C = ⊤ then ⊤
          else ENNReal.ofReal (F C.toNNReal ())) := by
  sorry
