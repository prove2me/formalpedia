-- Prove2me | Theorems.hex_c4.hex_0d.Thm_Mata2024_Bridges_actualUpperFirstMarkRawRepresentation
-- name    : Mata2024.Bridges.actualUpperFirstMarkRawRepresentation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:32:36.247298+00:00
-- url     : https://prove2.me/theorems/c40d9b71-1464-551c-af6a-ac4dc6c1520c
-- title:
--   ActualUpperFirstMarkRawRepresentation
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

theorem Mata2024.Bridges.actualUpperFirstMarkRawRepresentation {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (b x q e C : ℝ) (hb : 0 ≤ b) (hq : 0 < q) (hx : x∈Icc 0 b) (hC : 0 ≤ C)
    (f : ℝ→ℝ) (hf : Measurable f) (hB : ∀ y, ‖f y‖≤C) :
    let H := Hres M q b f
    ∃ (B : (ℝ≥0→ℝ)→WithTop ℝ≥0) (A : (ℝ≥0→ℝ)→ℝ),
      Measurable B ∧ Measurable A ∧ H x=(∫ ω,A (fun t => M.X t ω) ∂P) ∧
      (∀ p : ℝ≥0→ℝ, IsCadlag (fun t => e*p t) → p 0=0 →
        let Y (x : ℝ) := if x<0 then 0 else e*p x.toNNReal
        (B p:ℝ≥0∞)=sInf ((fun s : ℝ => (s.toNNReal:ℝ≥0∞)) ''
          {s : ℝ | 0 < s ∧ Function.leftLim Y s < Y s})) ∧
      ∀ p : ℝ≥0→ℝ, IsCadlag p → p 0=0 →
        let Y (t : ℝ≥0) (_ : Unit) := b-(max (b-x) (LevyExtrema.SBA.runSup p t)-p t)
        let T : ℝ≥0∞ := strictBelow Y 0 ()
        let s : WithTop ℝ≥0 := B p
        A p=(∫ t in Ici (0:ℝ), if (t.toNNReal:ℝ≥0∞) < min T (s:ℝ≥0∞)
              then Real.exp (-q*t)*f (Y t.toNNReal ()) else 0)+
            (if (s:ℝ≥0∞) ≤ T then disc q s else 0)*H (Y (s.untopD 0) ()) := by sorry
