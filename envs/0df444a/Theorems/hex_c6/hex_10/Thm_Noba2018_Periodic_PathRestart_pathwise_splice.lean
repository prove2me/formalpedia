-- Prove2me | Theorems.hex_c6.hex_10.Thm_Noba2018_Periodic_PathRestart_pathwise_splice
-- name    : Noba2018.Periodic.PathRestart.pathwise_splice
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:45:40.029484+00:00
-- url     : https://prove2.me/theorems/c6100caa-09e6-5b07-a2c8-3d7b1d30b670
-- title:
--   Pathwise splice of the actual periodically reflected reserve
-- statement:
--   Pathwise splice of the actual periodically reflected reserve.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic
import Definitions.hex_cb.hex_35.Def_Noba2018_Periodic_PathRestart
open MeasureTheory Set
open scoped NNReal ENNReal _root_.Classical
set_option autoImplicit false
noncomputable section

open Noba2018.Periodic.PathRestart

theorem Noba2018.Periodic.PathRestart.pathwise_splice (X : ℝ≥0 → ℝ) (T : ℕ → ℝ≥0) (ht : StrictMono T) (hdiv : Filter.Tendsto T Filter.atTop Filter.atTop)
    (q x b : ℝ) :
    let s := T 0
    let y := x + X s
    let X' := fun t => X (s+t)-X s
    let T' := fun n => T (n+1)-s
    (pathBarrierEarned X T q x b 0 =
      if ∀ t < s, 0 ≤ x+X t then ENNReal.ofReal (Real.exp (-q*(s : ℝ))*max 0 (y-b)) else 0) ∧
    ∀ n : ℕ, pathBarrierEarned X T q x b (n+1) =
      if ∀ t < s, 0 ≤ x+X t then ENNReal.ofReal (Real.exp (-q*(s : ℝ)))*
        pathBarrierEarned X' T' q (min b y) b n else 0 := by sorry
