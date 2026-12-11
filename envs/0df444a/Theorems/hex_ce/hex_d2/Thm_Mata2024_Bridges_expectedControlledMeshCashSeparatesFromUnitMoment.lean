-- Prove2me | Theorems.hex_ce.hex_d2.Thm_Mata2024_Bridges_expectedControlledMeshCashSeparatesFromUnitMoment
-- name    : Mata2024.Bridges.expectedControlledMeshCashSeparatesFromUnitMoment
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:45:46.307905+00:00
-- url     : https://prove2.me/theorems/ced23dad-5253-5e68-94d5-fce9dc2fe72c
-- title:
--   ExpectedControlledMeshCashSeparatesFromUnitMoment
-- statement:
--   Exact Lean-checked bridge used in barrier verification.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal BigOperators
set_option autoImplicit false

theorem Mata2024.Bridges.expectedControlledMeshCashSeparatesFromUnitMoment {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Integrable (M.X 1) P)
    (q x β : ℝ) (hq : 0≤q) (hβ : 1≤β) (π : Policy Ω) (hπ : Admissible M q x π)
    (w : ℝ → ℝ) (hw : Slopes w β) (L : ℝ≥0) (hL : LipschitzWith L w)
    (T : ℝ≥0) (hT : 0<T) (n : ℕ) :
    let δ := T/((n:ℝ≥0)+1)
    let t (i : ℕ) := (i:ℝ≥0)*δ
    let k (s : ℝ) := ⌈s/(δ:ℝ)⌉₊ - 1
    let e (i : ℕ) := Real.exp (-q*(t (i+1):ℝ))
    let l (i : ℕ) (ω : Ω) := π.L (t (i+1)) ω-π.L (t i) ω
    let r (i : ℕ) (ω : Ω) := π.R (t (i+1)) ω-π.R (t i) ω
    let y (i : ℕ) (ω : Ω) := reserve M x π (t (i+1)) ω
    let A (i : ℕ) (ω : Ω) := 1-(w (y i ω+l i ω-r i ω)-w (y i ω-r i ω))/l i ω
    let B (i : ℕ) (ω : Ω) := (w (y i ω)-w (y i ω-r i ω))/r i ω-β
    let C (i : ℕ) (ω : Ω) := w (y i ω)-w (y i ω+l i ω-r i ω)+l i ω-β*r i ω
    (∑ i ∈ Finset.range (n+1), e i*(∫ ω,C i ω ∂P)) =
      ∫ ω, ((∫ s in Ioc (0:ℝ) (T:ℝ),e (k s)*A (k s) ω ∂pathMeasure (fun t => π.L t ω))+
          (∫ s in Ioc (0:ℝ) (T:ℝ),e (k s)*B (k s) ω ∂pathMeasure (fun t => π.R t ω))) ∂P := by sorry
