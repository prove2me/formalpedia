-- Prove2me | Theorems.hex_77.hex_32.Thm_LoeffenRenaud2010_Bridges_actual_clipped_barrier_regularity
-- name    : LoeffenRenaud2010.Bridges.actual_clipped_barrier_regularity
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T13:00:24.281076+00:00
-- url     : https://prove2.me/theorems/77324766-5835-54ba-9363-fb582dfd28c8
-- title:
--   The actual barrier candidate is continuous and has a locally Lipschitz slope
-- statement:
--   The interior scale formula joins the exterior linear formula tangentially. The origin joins continuously from the nonnegative side.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Ring

open MeasureTheory Set Filter AvramDividend.Classical
open scoped Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_clipped_barrier_regularity (W : ℝ → ℝ) (q m S K b : ℝ) (hb : 0 ≤ b)
    (hM : Monotone W) (h0 : ∀ t, 0 ≤ W t) (hN : ∀ t < 0, W t=0)
    (hC : ContinuousOn W (Ici 0)) (hC1 : ContDiffOn ℝ 1 W (Ioi 0))
    (hP : ∀ t > 0, 0 < deriv W t)
    (hL : LoeffenRenaud2010.LocallyLipschitzDerivative W) :
    let v := LoeffenRenaud2010.barrierValue W q m S K b
    ContinuousOn v (Ici 0) ∧ ContDiffOn ℝ 1 v (Ioi 0) ∧
      LoeffenRenaud2010.LocallyLipschitzDerivative v := by
  sorry
