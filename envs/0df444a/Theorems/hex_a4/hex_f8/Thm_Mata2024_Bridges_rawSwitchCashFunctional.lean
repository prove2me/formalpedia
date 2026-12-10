-- Prove2me | Theorems.hex_a4.hex_f8.Thm_Mata2024_Bridges_rawSwitchCashFunctional
-- name    : Mata2024.Bridges.rawSwitchCashFunctional
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:30:53.890035+00:00
-- url     : https://prove2.me/theorems/a4f849ad-7e19-5f3d-8497-6f87df4562be
-- title:
--   Raw Switch Cash Functional
-- statement:
--   Raw Switch Cash Functional. Exact supporting result for the fixed-barrier regime-switching restart and discounted continuation.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000

theorem Mata2024.Bridges.rawSwitchCashFunctional {E : Type} [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (hE : ∀ A : Set E, MeasurableSet A) (q : E→ℝ) (i : E)
    (B : E → ℝ≥0×(ℝ×(ℝ≥0→ℝ)) → ℝ) (L R : E → ℝ≥0×(ℝ×(ℝ≥0→ℝ)) → ℝ≥0∞)
    (hB : ∀ j, Measurable (B j)) (hL : ∀ j, Measurable (L j)) (hR : ∀ j, Measurable (R j)) :
    let A := {a : ℕ×E×E // a.2.1 ≠ a.2.2}
    let U := (ℕ→E×ℝ≥0)×(((ℕ×E)→(ℝ≥0→ℝ))×(A→ℝ))
    let state (p : U) (n : ℕ) := if n = 0 then i else (p.1 (n-1)).1
    let hold (p : U) (n : ℕ) := (p.1 n).2
    let drv (p : U) (n : ℕ) := p.2.1 (n,state p n)
    let mark (p : U) (n : ℕ) :=
      if h : state p n ≠ state p (n+1) then p.2.2 ⟨(n,state p n,state p (n+1)),h⟩ else 0
    let z (x : ℝ) (p : U) : ℕ → ℝ := Nat.rec x (fun n y => B (state p n) (hold p n,y,drv p n)+mark p n)
    let d (p : U) (n : ℕ) := ENNReal.ofReal (Real.exp (-(∑ k ∈ Finset.range n,q (state p k)*(hold p k:ℝ))))
    (Measurable (fun p : ℝ×U => ∑' n,d p.2 n * L (state p.2 n) (hold p.2 n,z p.1 p.2 n,drv p.2 n))) ∧
    (Measurable (fun p : ℝ×U => ∑' n,d p.2 n * R (state p.2 n) (hold p.2 n,z p.1 p.2 n,drv p.2 n))) := by sorry
