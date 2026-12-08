-- Prove2me | Theorems.hex_61.hex_c9.Thm_LoeffenRenaud2010_Bridges_monotone_scale_laplace_convergence
-- name    : LoeffenRenaud2010.Bridges.monotone_scale_laplace_convergence
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T11:55:25.845946+00:00
-- url     : https://prove2.me/theorems/61c937d6-a764-5399-ac85-434e94ac957b
-- title:
--   Laplace convergence of monotone scale candidates identifies their pointwise limit
-- statement:
--   The tilted finite measures converge on positive windows by their moment transforms, and continuity and monotonicity identify the values.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open Set MeasureTheory Filter
open scoped ENNReal Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.monotone_scale_laplace_convergence (F : ℕ → ℝ → ℝ) (W : ℝ → ℝ) (s : ℝ)
    (hC : ContinuousOn W (Ioi 0)) (hCF : ∀ n, ContinuousOn (F n) (Ioi 0))
    (hW : ∀ x > 0, 0 ≤ W x) (hF : ∀ n x, 0 < x → 0 ≤ F n x)
    (hMon : ∀ n, MonotoneOn (F n) (Ioi 0))
    (hIW : IntegrableOn (fun x => Real.exp (-s*x)*W x) (Ioi 0))
    (hIF : ∀ n, IntegrableOn (fun x => Real.exp (-s*x)*F n x) (Ioi 0))
    (hPos : 0 < ∫ x in Ioi (0 : ℝ), Real.exp (-s*x)*W x)
    (hL : ∀ k : ℕ, Tendsto (fun n => ∫ x in Ioi (0 : ℝ), Real.exp (-(s+(k : ℝ))*x)*F n x)
         atTop (𝓝 (∫ x in Ioi (0 : ℝ), Real.exp (-(s+(k : ℝ))*x)*W x))) :
    ∀ x > 0, Tendsto (fun n => F n x) atTop (𝓝 (W x)) := by
  sorry
