-- Prove2me | Theorems.hex_b3.hex_cd.Thm_Auto_smoothDecay
-- name    : Auto.smoothDecay
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:02:24.712175+00:00
-- url     : https://prove2.me/theorems/b3cd0281-4dc2-5b88-a36b-82a0dab9be02
-- title:
--   Auto: smooth Decay
-- statement:
--   **Lemma.**
--
--   Let $N\geq 2$ be an integer. Let $\zeta:\mathbb{R}\to\mathbb{C}$ be an $N$ times continuously
--   differentiable function with compact support. Then the function $\phi=\mathcal F^{-1}\zeta$ belongs
--   to $W_0(\mathbb{R})$ and we have for all $x\in\mathbb{R}$, $x\neq0$, the estimate
--
--   $$
--   |\phi(x)|\le \min(\|\widehat{\phi}\|_1, \|\widehat{\phi}^{(N)}\|_1 (2\pi)^{-N} |x|^{-N}).
--   $$
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L294-L342
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L294-L342

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section

theorem Auto.smoothDecay (N : ℕ) (hN : 2 ≤ N) (zeta : ℝ → ℂ)
    (hzeta : ContDiff ℝ N zeta) (hzetaSupport : HasCompactSupport zeta) :
    MemW0 (FourierTransformInv.fourierInv zeta) ∧
      ∀ x : ℝ, x ≠ 0 →
        ‖FourierTransformInv.fourierInv zeta x‖ ≤
          min (∫ xi : ℝ, ‖zeta xi‖)
            ((2 * Real.pi)⁻¹ ^ N * |x|⁻¹ ^ N *
              ∫ xi : ℝ, ‖iteratedDeriv N zeta xi‖) := by sorry
