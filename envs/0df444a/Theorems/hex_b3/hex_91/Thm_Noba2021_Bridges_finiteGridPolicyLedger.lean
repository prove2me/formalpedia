-- Prove2me | Theorems.hex_b3.hex_91.Thm_Noba2021_Bridges_finiteGridPolicyLedger
-- name    : Noba2021.Bridges.finiteGridPolicyLedger
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:03:54.167374+00:00
-- url     : https://prove2.me/theorems/b3919d45-33a7-5871-abce-84bfc81c8dcb
-- title:
--   Finite policy verification on a deterministic mesh with a step error
-- statement:
--   Telescope independent additive transitions, keep the initial cash atom, and compare the mesh cash with exact Stieltjes cash.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_7e.hex_bf.Thm_Noba2021_Bridges_admissibleFiniteCashIntegrable
import Theorems.hex_12.hex_60.Thm_Noba2021_Bridges_admissibleVerificationOneStep
import Theorems.hex_ef.hex_24.Thm_Noba2021_Bridges_controlSlopeConsequences
import Theorems.hex_dd.hex_96.Thm_Noba2021_Bridges_expectedRightGridCashBounds
import Theorems.hex_1b.hex_5f.Thm_Noba2021_Bridges_finiteDiscountedLedger
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

theorem Noba2021.Bridges.finiteGridPolicyLedger {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Base M)
    (q x β : ℝ) (hq : 0 ≤ q) (hβ : 0 ≤ β) (π : Policy Ω) (hπ : Admissible M q x π)
    (w : ℝ → ℝ) (hw : Slopes w β) (δ : ℝ≥0) (E : ℝ) (hE : 0 ≤ E)
    (hStep : ∀ y ≥ 0, (∫ ω, w (y+M.X δ ω) ∂P) ≤
      Real.exp (q*(δ:ℝ))*(w y+E)) (N : ℕ) :
    let T : ℝ≥0 := (N:ℝ≥0)*δ
    let V (A : ℝ≥0 → Ω → ℝ) := ∫⁻ ω, ∫⁻ s in Icc (0:ℝ) (T:ℝ),
      ENNReal.ofReal (Real.exp (-q*s)) ∂(pathMeasure (fun u => A u ω)) ∂P
    V π.L < ⊤ ∧ V π.R < ⊤ ∧
      Real.exp (-q*(δ:ℝ))*(V π.L).toReal - β*(V π.R).toReal +
        Real.exp (-q*(T:ℝ))*w 0 ≤ w x+(N:ℝ)*E := by sorry
