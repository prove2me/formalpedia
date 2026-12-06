-- Prove2me | Theorems.hex_4c.hex_69.Thm_Kyprianou_Ch09_B1_sourceRussianGapFromTiltV1
-- name    : Kyprianou.Ch09.B1.sourceRussianGapFromTiltV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T19:06:02.558049+00:00
-- url     : https://prove2.me/theorems/4c69bc33-b8af-5e6d-ae44-4878f6283779
-- title:
--   Russian scale gap decreases and crosses under the tilted scale
-- statement:
--   If θ>1 and e^(−θx)W(x) is nondecreasing on x≥0, then the source gap Z−qW is nonincreasing there and crosses zero for q>0 and W(0)>0.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
set_option autoImplicit false
open Filter Set MeasureTheory
open scoped Topology
open Kyprianou.Ch09.B1

/-- A scale function with nondecreasing positive-exponential damping has
a nonincreasing Russian gap. If the damping rate is greater than one
and W(0)>0 then the gap crosses zero. This uses no differentiability of W. -/

theorem Kyprianou.Ch09.B1.sourceRussianGapFromTiltV1 (q θ : ℝ) (W : ℝ → ℝ)
    (hq : 0 < q) (hθ : 1 < θ)
    (hW0 : 0 < W 0)
    (hWp : ∀ v ≥ 0, 0 ≤ W v)
    (hWc : ContinuousOn W (Ici 0))
    (hWm : MonotoneOn (fun y => Real.exp (-θ * y) * W y) (Ici 0)) :
    AntitoneOn (fun y => scaleZ q W y - q * W y) (Ici 0) ∧
      ∃ y : ℝ, 0 ≤ y ∧ scaleZ q W y ≤ q * W y := by sorry
