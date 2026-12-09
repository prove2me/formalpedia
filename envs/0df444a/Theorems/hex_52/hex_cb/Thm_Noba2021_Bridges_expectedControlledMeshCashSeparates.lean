-- Prove2me | Theorems.hex_52.hex_cb.Thm_Noba2021_Bridges_expectedControlledMeshCashSeparates
-- name    : Noba2021.Bridges.expectedControlledMeshCashSeparates
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T20:36:10.278905+00:00
-- url     : https://prove2.me/theorems/52cb6cde-852f-5508-b53e-e5c8f3e9c0f3
-- title:
--   Each expected grid cash correction separates into two Stieltjes integrals
-- statement:
--   Split the scalar chord exactly per cell, then represent the two sums as actual dividend and lower cash integrals.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Theorems.hex_40.hex_ce.Thm_Noba2021_Bridges_stieltjesUniformCashCellRepresentation
import Theorems.hex_c2.hex_9a.Thm_Noba2021_Bridges_cashCellChordSeparation
import Theorems.hex_58.hex_40.Thm_Noba2021_Bridges_controlledGridStepExact
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal BigOperators
set_option autoImplicit false

theorem Noba2021.Bridges.expectedControlledMeshCashSeparates {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Base M)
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
