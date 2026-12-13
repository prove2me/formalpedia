-- Prove2me | Theorems.hex_89.hex_b2.Thm_RefractedLevy2010_Bridges_movingTailLaplace
-- name    : RefractedLevy2010.Bridges.movingTailLaplace
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T12:46:42.925777+00:00
-- url     : https://prove2.me/theorems/89b213fa-7f4b-5649-89dd-a48ca4a10051
-- title:
--   Laplace tails converge at changing parameters above a common tilt
-- statement:
--   Split the integral at a finite cutoff; use compact convergence and a uniform tail bound from a fixed exponential moment.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 550000

theorem RefractedLevy2010.Bridges.movingTailLaplace (F : ℝ → ℝ) (Fn : ℕ → ℝ → ℝ) (r : ℝ) (rn : ℕ → ℝ)
    (s a : ℝ) (hs : 0 ≤ s) (ha : 0 ≤ a) (hsr : s < r)
    (hR : Tendsto rn atTop (𝓝 r))
    (hFm : Measurable F) (hFC : ContinuousOn F (Ici 0)) (hFnm : ∀ n, Measurable (Fn n))
    (hN : ∀ x > 0, 0 ≤ F x) (hNn : ∀ n x, 0 < x → 0 ≤ Fn n x)
    (hI : IntegrableOn (fun x => Real.exp (-s*x)*F x) (Ioi 0))
    (hIn : ∀ᶠ n in atTop, IntegrableOn (fun x => Real.exp (-s*x)*Fn n x) (Ioi 0))
    (M : ℝ) (hM : 0 < M)
    (hMI : (∫ x in Ioi (0 : ℝ), Real.exp (-s*x)*F x) ≤ M)
    (hMn : ∀ᶠ n in atTop, (∫ x in Ioi (0 : ℝ), Real.exp (-s*x)*Fn n x) ≤ M)
    (hu : ∀ K : ℝ, 0 ≤ K → TendstoUniformlyOn Fn F atTop (Icc 0 K)) :
    Tendsto (fun n => ∫ x in Ioi a, Real.exp (-rn n*x)*Fn n x)
      atTop (𝓝 (∫ x in Ioi a, Real.exp (-r*x)*F x))  := by sorry
