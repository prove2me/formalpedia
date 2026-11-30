-- Prove2me | Theorems.hex_8b.hex_5b.Thm_Auto_smoothDecay2
-- name    : Auto.smoothDecay2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:56:29.512048+00:00
-- url     : https://prove2.me/theorems/8b5bdd3e-96d3-4f8a-8f37-07dfef90b352
-- title:
--   Auto: smooth Decay2
-- statement:
--   **Lemma.**
--
--   Let $N\geq 2$ be an integer. Let $\zeta:\mathbb{R}\to\mathbb{C}$ be an $N$ times continuously
--   differentiable function with compact support.
--   Then the function $\phi=\mathcal F^{-1} \zeta$ belongs to $W_0(\mathbb{R})$ and we have for all
--   $x\in \mathbb{R}$ the estimate
--
--   $$
--   |\phi(x)|\leq C_{\text{lem:smoothdecay2}, N} \max(\|\widehat{\phi}\|_\infty, (2\pi
--   )^{-N}\|\widehat{\phi}^{(N)}\|_\infty)|\operatorname{supp} (\widehat{\phi})|   \langle x\rangle^{N}
--   $$
--
--   with $C_{\text{lem:smoothdecay2}, N}=2^{N} $.
--
--   See also `Auto.smoothDecay2`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L4587-L4704
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L4587-L4704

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

theorem Auto.smoothDecay2 (N : ℕ) (hN : 2 ≤ N) (zeta : ℝ → ℂ)
    (hzeta : ContDiff ℝ N zeta) (hzetaSupport : HasCompactSupport zeta) :
    MemW0 (FourierTransformInv.fourierInv zeta) ∧
      ∀ x : ℝ, ‖FourierTransformInv.fourierInv zeta x‖ ≤
        C_smoothDecay2 N *
          max (sSup (Set.range fun xi : ℝ => ‖zeta xi‖))
            ((2 * Real.pi)⁻¹ ^ N *
              sSup (Set.range fun xi : ℝ => ‖iteratedDeriv N zeta xi‖)) *
          (volume (tsupport zeta)).toReal * bracketBump x ^ N := by sorry
