-- Prove2me | Theorems.hex_d6.hex_28.Thm_LoeffenRenaud2010_Bridges_actual_barrier_above_hjb
-- name    : LoeffenRenaud2010.Bridges.actual_barrier_above_hjb
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T12:55:01.660715+00:00
-- url     : https://prove2.me/theorems/d6284072-22ff-5fca-8757-aab362f94af9
-- title:
--   The optimal barrier candidate satisfies the generator inequality above the barrier
-- statement:
--   The tangent continuation has the same slope, larger diffusion curvature, and dominates the jump comparison from every lower reserve.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_barrier_above_hjb {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q m S K b x : ℝ) (hq : 0 ≤ q)
    (W : ℝ → ℝ) (hb : 0 ≤ b) (hbx : b < x)
    (hC : ContinuousOn W (Ici 0)) (hN : ∀ t < 0, W t = 0)
    (hM : Monotone W) (hWb : 0 ≤ W b)
    (hD : ∀ t > 0, DifferentiableAt ℝ W t)
    (hP : ∀ t > 0, 0 < deriv W t)
    (hBC : ContinuousOn (LoeffenRenaud2010.base W q m S K) (Ici 0))
    (hMax : LoeffenRenaud2010.F W q m S K x ≤ LoeffenRenaud2010.F W q m S K b)
    (hAnti : AntitoneOn (LoeffenRenaud2010.F W q m S K) (Ioi b)) :
    let v := LoeffenRenaud2010.barrierValue W q m S K b
    let g := fun t => LoeffenRenaud2010.base W q m S K t+LoeffenRenaud2010.F W q m S K x*W t
    X.GeneratorIntegrable v x → X.GeneratorIntegrable g x →
    X.generator g x-q*g x=0 →
    (X.σ ≠ 0 → DifferentiableAt ℝ (deriv g) x) →
    X.generator v x-q*v x ≤ 0 := by
  sorry
