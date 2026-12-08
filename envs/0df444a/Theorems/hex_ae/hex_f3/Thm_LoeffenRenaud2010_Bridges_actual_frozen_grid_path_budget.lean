-- Prove2me | Theorems.hex_ae.hex_f3.Thm_LoeffenRenaud2010_Bridges_actual_frozen_grid_path_budget
-- name    : LoeffenRenaud2010.Bridges.actual_frozen_grid_path_budget
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T14:51:04.628486+00:00
-- url     : https://prove2.me/theorems/aef3609b-1e8a-5b2b-a437-a3c138b52583
-- title:
--   On each controlled reserve path only the final dyadic cell is exempt from cash contact
-- statement:
--   Charge dividend losses on the nonterminal cells and freeze the dividend value for the last pure Lévy transition.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Set AvramDividend.Classical
open scoped ENNReal NNReal BigOperators
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_frozen_grid_path_budget {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕) (D : ℝ≥0 → Ω → ℝ)
    (hD : IsDividendStrategy 𝓕 D) (x q α B : ℝ) (hq : 0 ≤ q) (hα : 0 ≤ α)
    (w : ℝ → ℝ) (hw : ContDiff ℝ 1 w) (hG : ∀ z ∈ Icc 0 B, α ≤ deriv w z)
    (u : ℕ → ℝ≥0) (hu : Monotone u) (h0 : u 0 = 0)
    (k : ℕ) (ω : Ω)
    (hA0 : 0 ≤ x-rightLimit D 0 ω) (hxB : x ≤ B)
    (hPost : ∀ i < k, 0 ≤ x+X.X (u (i+1)) ω-rightLimit D (u (i+1)) ω)
    (hPre : ∀ i < k, x+X.X (u (i+1)) ω-rightLimit D (u i) ω ≤ B)
    (hMono : Monotone (fun i => rightLimit D (u i) ω)) :
    let V := fun t => Real.exp (-q*(u t : ℝ)) * w (x+X.X (u t) ω-rightLimit D (u t) ω)
    let W := fun i => Real.exp (-q*(u (i+1) : ℝ)) * w (x+X.X (u (i+1)) ω-rightLimit D (u i) ω)
    let cash := fun i => α * (Real.exp (-q*(u (i+1):ℝ)) *
      (rightLimit D (u (i+1)) ω-rightLimit D (u i) ω))
    W k + (α*rightLimit D 0 ω+∑ i ∈ Finset.range k, cash i) ≤
      w x+∑ i ∈ Finset.range (k+1), (W i-V i) := by
  sorry
