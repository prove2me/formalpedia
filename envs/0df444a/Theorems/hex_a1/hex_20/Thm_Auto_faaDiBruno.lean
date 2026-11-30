-- Prove2me | Theorems.hex_a1.hex_20.Thm_Auto_faaDiBruno
-- name    : Auto.faaDiBruno
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:52:23.420142+00:00
-- url     : https://prove2.me/theorems/a1200458-833f-450f-9e65-e07b4e283108
-- title:
--   Auto: faa Di Bruno
-- statement:
--   **Lemma.**
--
--   Let $N\in\mathbb{N}$, $\nu\in[-1,0)$, $t\ge\sqrt3/2$, and let $S(\xi)=(1-\mathfrak{g}(t\xi))^\nu-1$
--   for $\xi\ne0$. For $|\xi|\ge1/2$,
--
--   $$
--   |S^{(N)}(\xi)|\le C_{\text{L:faa-di-bruno},N}|\xi|^{-2},
--   $$
--
--   where
--
--   $$
--   C_{\text{L:faa-di-bruno},0}
--   =2C_{\text{L:derivative-estimate-for-G},0}C_{\text{Gaussian bump decay},0,2},
--   $$
--
--   and, for $N\ge1$,
--
--   $$
--   C_{\text{L:faa-di-bruno},N}
--   =2^{N+1}\sum_{p\in\Pi}C_{\text{L:derivative-estimate-for-G},|p|}
--   \prod_{B\in p}C_{\text{Gaussian bump decay},|B|,N+2}.
--   $$
--
--   Here $p$ runs through the partitions of $[N)$, $B$ through the blocks of $p$, $|p|$ is the number of
--   blocks, and $|B|$ is the size of $B$.
--
--   See also `Auto.faaDiBruno`,
--   `Auto.derivativeEstimateForG`,
--   `Auto.gaussianBumpDecay`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L11824-L11832
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L11824-L11832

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

theorem Auto.faaDiBruno (N : ℕ) {nu t xi : ℝ}
    (hnu : nu ∈ Set.Ico (-1 : ℝ) 0)
    (ht : Real.sqrt 3 / 2 ≤ t) (hxi : 1 / 2 ≤ |xi|) :
    |iteratedDeriv N (fun y : ℝ => (1 - Auto.gaussian (t * y)) ^ nu - 1) xi| ≤
      C_faaDiBruno N * |xi|⁻¹ ^ 2 := by sorry
