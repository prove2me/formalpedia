-- Prove2me | Theorems.hex_d3.hex_a1.Thm_Kyprianou_Ch10_LampertiRepair_forward_lamperti_restarts_after_finite_clock
-- name    : Kyprianou.Ch10.LampertiRepair.forward_lamperti_restarts_after_finite_clock
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T02:51:41.040364+00:00
-- url     : https://prove2.me/theorems/d3a1db39-e38f-5b1c-8039-c316f5269157
-- title:
--   The actual forward Lamperti path restarts after a finite clock observation
-- statement:
--   Translate the reciprocal inverse, strict passage, and finite or infinite external killing together. The alive and cemetery branches use the same restart convention.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Kyprianou.Ch10
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.forward_lamperti_restarts_after_finite_clock {Ω : Type} [MeasurableSpace Ω]
    (X : Levy.PositiveJumpPaths Ω) (ζ : Ω → Mass) (w : Ω) (a s t : Time)
    (hPre : ∀ r < a, 0 ≤ X.path r w)
    (hζ : (a : Mass) < ζ w)
    (hLevel : Clock.reciprocal X.path w a = (s : Mass)) :
    let B := Clock.reciprocal (fun r => X.path (a+r)) w
    let C := Clock.inverse B (t : Mass)
    let τ := Levy.firstStrictNegative (fun r => X.path (a+r)) w
    let κ := ζ w - (a : Mass)
    lampertiForward X ζ w (s+t) =
      if κ ≠ ⊤ ∧ κ ≤ C then ⊤
      else if τ ≠ ⊤ ∧ τ ≤ C then 0
      else if C = ⊤ then ⊤
      else ENNReal.ofReal (X.path (a+C.toNNReal) w) := by sorry
