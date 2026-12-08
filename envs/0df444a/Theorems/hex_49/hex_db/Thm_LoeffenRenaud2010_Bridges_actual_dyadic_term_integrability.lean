-- Prove2me | Theorems.hex_49.hex_db.Thm_LoeffenRenaud2010_Bridges_actual_dyadic_term_integrability
-- name    : LoeffenRenaud2010.Bridges.actual_dyadic_term_integrability
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T15:19:11.025174+00:00
-- url     : https://prove2.me/theorems/49dbf56e-53b6-5330-986e-c3a38b664f48
-- title:
--   The frozen-dividend last cell converges in expectation to the original stopped payoff
-- statement:
--   Use the exact original path limits and domination by the finite-horizon exponential running supremum.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_dyadic_term_integrability {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (q x : ℝ) (hq : 0 ≤ q) (T : ℝ≥0) (hT : 0 < T)
    (σ : Ω → ℝ≥0) (hσ : IsStoppingTime 𝓕 (fun z => (σ z : WithTop ℝ≥0)))
    (hs : ∀ w, σ w ≤ T) (N : ℕ) (c : ℕ → ℝ) :
    let f := fun z => ∑ i ∈ Finset.range N, c i * Real.exp ((i : ℝ)*z)
    let V := fun z => Real.exp (-q*(σ z : ℝ)) * f
      (if σ z = 0 then x-rightLimit D 0 z else riskProcess X x D (σ z) z)
    let u := fun n i : ℕ => (i:ℝ≥0)/(2:ℝ≥0)^n*T
    let m := fun n w => Nat.ceil (((σ w/T : ℝ≥0):ℝ)*(2:ℝ)^n)
    let G := fun n w => if m n w = 0 then
      Real.exp (-q*(u n 0:ℝ))*f (x+X.X (u n 0) w-rightLimit D (u n 0) w)
      else Real.exp (-q*(u n (m n w):ℝ))*f
        (x+X.X (u n (m n w)) w-rightLimit D (u n (m n w-1)) w)
    Integrable V P ∧ (∀ n, Integrable (G n) P) ∧
      Tendsto (fun n => ∫ w, G n w ∂P) atTop (𝓝 (∫ w, V w ∂P)) := by
  sorry
