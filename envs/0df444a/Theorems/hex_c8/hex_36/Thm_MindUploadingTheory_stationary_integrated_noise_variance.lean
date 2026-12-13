-- Prove2me | Theorems.hex_c8.hex_36.Thm_MindUploadingTheory_stationary_integrated_noise_variance
-- name    : MindUploadingTheory.stationary_integrated_noise_variance
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T18:16:47.332898+00:00
-- url     : https://prove2.me/theorems/c8360256-0fc3-5beb-98dc-57472e3e2788
-- title:
--   The full covariance function determines integrated stationary noise variance
-- statement:
--   For a jointly measurable centered process with integrable pointwise second moments and continuous stationary covariance, the integrated signal is integrable and square-integrable, has mean zero, and has variance given by the full covariance integral. No Gaussian assumption is required.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book (2026-11-30), explicit mathematical extension dated 2026-12-02. https://github.com/yasufumi-nakata/Neuroscience-unresolved-issues/tree/88f39788c3f49fd7b65205a6afa00a246db5a9ed/theory/mind-uploading-problem-book . Exact assumptions and limits are reproduced in the mission.

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset
open MeasureTheory
open scoped BigOperators

namespace MindUploadingTheory

theorem stationary_integrated_noise_variance
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (xi : ℝ → Omega → ℝ) (C : ℝ → ℝ) (T : ℝ) (hT : 0 ≤ T)
    (hmeas : Measurable (fun w : ℝ × Omega => xi w.1 w.2))
    (hsecond : ∀ t, Integrable (fun w => (xi t w)^2) P)
    (hmean : ∀ t, (∫ w, xi t w ∂P) = 0)
    (hcov : ∀ s t, (∫ w, xi s w * xi t w ∂P) = C (t-s))
    (hC : Continuous C) :
    let I : Omega → ℝ := fun w => ∫ t in (0:ℝ)..T, xi t w
    Integrable I P ∧ Integrable (fun w => (I w)^2) P ∧
    (∫ w, I w ∂P) = 0 ∧
    (∫ w, (I w)^2 ∂P) = 2 * ∫ s in (0:ℝ)..T, (T-s)*C s := by sorry

end MindUploadingTheory
