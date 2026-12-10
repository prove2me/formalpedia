-- Prove2me | Theorems.hex_8a.hex_1b.Thm_Mata2024_Bridges_expectedUpperEpisodeRewardSum
-- name    : Mata2024.Bridges.expectedUpperEpisodeRewardSum
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T17:49:21.168885+00:00
-- url     : https://prove2.me/theorems/8a1bb2f9-452e-5b63-85e5-7a6b3ac4f385
-- title:
--   expectedUpperEpisodeRewardSum
-- statement:
--   Sum the discounted whole-path restart rewards over the upper episodes, keeping the exponential rate normalization.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Noba2021
open scoped ENNReal NNReal Topology
set_option autoImplicit false
noncomputable section
open scoped Classical

theorem Mata2024.Bridges.expectedUpperEpisodeRewardSum {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (q a x : ℝ) (hq : 0<q) (ha : 0<a)
    (f : ℝ→ℝ) (hf : Measurable f) (C : ℝ) (hfC : ∀ y,0≤f y ∧ f y≤C)
    (U D : ℕ→Ω→WithTop ℝ≥0)
    (hS : ∀ n,IsStoppingTime F (U n) ∧ IsStoppingTime F (D n))
    (hInit : U 0=firstAbove (lower M x) a)
    (hClock : let A (p : ℝ≥0 → ℝ) := firstAbove (fun t (_ : Unit) => LevyExtrema.SBA.runSup p t-p t) a ()
      (∀ n, (∀ ω, U n ω=⊤ → D n ω=⊤) ∧ (∀ ω, D n ω=⊤ → U (n+1) ω=⊤) ∧
        (∀ᵐ ω ∂P, ∀ s : ℝ≥0, U n ω=(s:WithTop ℝ≥0) →
          let L : ℝ≥0∞ := A (fun u => M.X (s+u) ω-M.X s ω)
          (D n ω:ℝ≥0∞)=(s:ℝ≥0∞)+L) ∧
        (∀ᵐ ω ∂P, ∀ s : ℝ≥0, D n ω=(s:WithTop ℝ≥0) →
          let L : ℝ≥0∞ := A (fun u => -(M.X (s+u) ω-M.X s ω))
          (U (n+1) ω:ℝ≥0∞)=(s:ℝ≥0∞)+L)))
    (hSum : Summable (fun n => ∫ ω,disc q (U n ω) ∂P))
    (hAD : ∀ᵐ ω ∂P, (∀ n, U n ω ≤ D n ω ∧ D n ω ≤ U (n+1) ω) ∧
        ∀ t : ℝ≥0, ∃ N : ℕ, ∀ n ≥ N,
          (t:WithTop ℝ≥0) < U n ω ∧ (t:WithTop ℝ≥0) < D n ω)
    (Z : Ω×ℝ→ℝ) (hmZ : Measurable Z)
    (hZ : ∀ᵐ ω ∂P, ∀ t,Z (ω,t)=reserve M x (barrier M a x) t.toNNReal ω) :
    let S (n : ℕ) : Set (Ω×ℝ) := {z | U n z.1≤(z.2.toNNReal:WithTop ℝ≥0) ∧
      (z.2.toNNReal:WithTop ℝ≥0)<D n z.1}
    let δ (p : ℝ≥0→ℝ) := firstAbove (fun t (_ : Unit) => LevyExtrema.SBA.runSup p t-p t) a ()
    let g (p : ℝ≥0→ℝ) (u : ℝ≥0) := f (a-(LevyExtrema.SBA.runSup p u-p u))
    (∫ z,(⋃ n,S n).indicator (f ∘ Z) z ∂P.prod (expMeasure q)) =
      q*(∑' n,∫ ω,disc q (U n ω) ∂P)*
        (∫ ω,∫ t in Ici (0:ℝ), if (t.toNNReal:WithTop ℝ≥0)<δ (fun u => M.X u ω)
          then Real.exp (-q*t)*g (fun u => M.X u ω) t.toNNReal else 0 ∂volume ∂P) := by sorry
