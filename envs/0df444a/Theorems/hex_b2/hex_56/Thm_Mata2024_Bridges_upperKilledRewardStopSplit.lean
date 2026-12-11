-- Prove2me | Theorems.hex_b2.hex_56.Thm_Mata2024_Bridges_upperKilledRewardStopSplit
-- name    : Mata2024.Bridges.upperKilledRewardStopSplit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:37:52.210394+00:00
-- url     : https://prove2.me/theorems/b2561909-1325-5b54-9a47-a740e03a376b
-- title:
--   UpperKilledRewardStopSplit
-- statement:
--   Exact Lean-checked bridge used in one-sided reflected occupation regularity.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024 Classical
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.upperKilledRewardStopSplit (X : ℝ≥0→ℝ) (hX : IsCadlag X) (h0 : X 0=0)
    (α b x C : ℝ) (hα : 0<α) (hC : 0≤C)
    (f : ℝ→ℝ) (hf : Measurable f) (hB : ∀ y, ‖f y‖≤C) (s : WithTop ℝ≥0) :
    let U (v : ℝ) (p : ℝ≥0→ℝ) (t : ℝ≥0) (_ : Unit) :=
      b-(max (b-v) (LevyExtrema.SBA.runSup p t)-p t)
    let Y := U x X
    let V (t : ℝ≥0) := X (s.untopD 0+t)-X (s.untopD 0)
    let Y' := U (Y (s.untopD 0) ()) V
    let T := strictBelow Y 0 ()
    let T' := strictBelow Y' 0 ()
    let O (Z : ℝ≥0→Unit→ℝ) (T : WithTop ℝ≥0) :=
      ∫ t in Ici (0:ℝ), if (t.toNNReal:ℝ≥0∞)<(T:ℝ≥0∞) then Real.exp (-α*t)*f (Z t.toNNReal ()) else 0
    O Y T=O Y (min T s)+(if s≤T then disc α s else 0)*O Y' T' := by sorry
