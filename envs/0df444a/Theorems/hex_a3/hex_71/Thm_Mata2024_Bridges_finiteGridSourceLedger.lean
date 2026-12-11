-- Prove2me | Theorems.hex_a3.hex_71.Thm_Mata2024_Bridges_finiteGridSourceLedger
-- name    : Mata2024.Bridges.finiteGridSourceLedger
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:14:03.449577+00:00
-- url     : https://prove2.me/theorems/a371c300-225b-5c50-b357-1f4f885d54f8
-- title:
--   Finite-grid verification including running reward
-- statement:
--   Telescope the one-step ledger. Keep the left-state reward sum while bounding actual discounted regulator cash by the grid cash sums.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.finiteGridSourceLedger {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Integrable (M.X 1) P)
    (q x β : ℝ) (hq : 0 ≤ q) (hβ : 0 ≤ β) (π : Policy Ω) (hπ : Admissible M q x π)
    (w : ℝ → ℝ) (hw : Slopes w β) (δ : ℝ≥0) (E : ℝ) (hE : 0 ≤ E)
    (p : ℝ → ℝ) (hp : ∀ s, Integrable (fun ω => p (reserve M x π s ω)) P)
    (hStep : ∀ y ≥ 0, (∫ ω, w (y+M.X δ ω) ∂P) ≤
      Real.exp (q*(δ:ℝ))*(w y+E-(δ:ℝ)*p y)) (N : ℕ) :
    let T : ℝ≥0 := (N:ℝ≥0)*δ
    let Q (n : ℕ) := Real.exp (-q*(n:ℝ)*(δ:ℝ))*(δ:ℝ)*(∫ ω, p (reserve M x π ((n:ℝ≥0)*δ) ω) ∂P)
    let V (A : ℝ≥0 → Ω → ℝ) := ∫⁻ ω, ∫⁻ s in Icc (0:ℝ) (T:ℝ),
      ENNReal.ofReal (Real.exp (-q*s)) ∂(pathMeasure (fun u => A u ω)) ∂P
    V π.L < ⊤ ∧ V π.R < ⊤ ∧
      Real.exp (-q*(δ:ℝ))*(V π.L).toReal - β*(V π.R).toReal +
        Real.exp (-q*(T:ℝ))*w 0 + (∑ n ∈ Finset.range N,Q n) ≤ w x+(N:ℝ)*E := by sorry
