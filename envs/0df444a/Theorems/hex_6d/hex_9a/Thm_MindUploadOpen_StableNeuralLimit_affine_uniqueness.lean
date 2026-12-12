-- Prove2me | Theorems.hex_6d.hex_9a.Thm_MindUploadOpen_StableNeuralLimit_affine_uniqueness
-- name    : MindUploadOpen.StableNeuralLimit.affine_uniqueness
-- status  : Open
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T20:28:49.385382+00:00
-- url     : https://prove2.me/theorems/6d9ac012-aba1-5e9c-a3a2-b2555691a6bc
-- title:
--   Known result 5.2(ii): uniqueness of the limit law for affine drift
-- statement:
--   If $1\leq\alpha<2$ and the drift is affine, $f(x)=-\kappa x+c$, then for every positive finite time horizon, nonnegative Brownian noise strength, mean coupling coefficient, initial probability distribution, and bounded Lipschitz activation, exactly one solution law satisfies the limit equation; $\kappa$ and $c$ are real.
-- source:
--   Jonathan Touboul, Universality in randomly connected neural networks: old and new on a conjecture of Geman and Hwang, arXiv:2610.38893v1, 28 October 2026, https://arxiv.org/html/2610.38893v1 . Theorem 5.2(ii), together with (i), Section 5.3 and Appendix C. The conclusion is uniqueness of the path law, not uniqueness of an arbitrarily chosen coupling or of all witness probability spaces.

import Definitions.hex_59.hex_96.Def_MOP_StableNeuralLimit

noncomputable section
open MeasureTheory MindUploadOpen.StableNeuralLimit

theorem MindUploadOpen.StableNeuralLimit.affine_uniqueness
    (T : Horizon) (α noise μ κ c : ℝ) (hα : 1 ≤ α ∧ α < 2) (hnoise : 0 ≤ noise)
    (μ₀ : ProbabilityMeasure ℝ) (S : ℝ → ℝ) (K : NNReal)
    (hS : LipschitzWith K S) (hb : boundedActivation S) :
    ∃! Q : ProbabilityMeasure (Path T),
      LimitLaw T α noise μ μ₀ (fun x => -κ * x + c) S Q := by
  sorry
