-- Prove2me | Theorems.hex_78.hex_48.Thm_Mata2024_Bridges_adaptedObservedTailSection
-- name    : Mata2024.Bridges.adaptedObservedTailSection
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:48:54.012113+00:00
-- url     : https://prove2.me/theorems/7848f051-6456-5bc5-985e-c319dacdddfe
-- title:
--   Adapted Observed Tail Section
-- statement:
--   Adapted Observed Tail Section. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000

theorem Mata2024.Bridges.adaptedObservedTailSection {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i j : E) (T : ℝ≥0) (Y : ℝ≥0→ℝ) (m c : ℝ)
    (G : (t : ℝ≥0) → (Iic t→ℝ×E) → ℝ) (hmG : ∀ t, Measurable (G t)) :
    let O (s : ℝ≥0) (ω : Ω) := if s<T then (Y s,i)
      else (Y T+m+S.X (s-T) ω,S.H (s-T) ω)
    let d (n k : ℕ) := (k:ℝ≥0)/(2:ℝ≥0)^n
    let C (n : ℕ) (t : ℝ≥0) := Nat.ceil ((t:ℝ)*(2:ℝ)^n)+1
    let u (n : ℕ) (t : ℝ≥0) := d n (C n (T+t))
    Adapted (S.Fmap j) (fun t ω => limUnder atTop (fun n => G (u n t) (fun s => O s.val ω))-c) := by sorry
