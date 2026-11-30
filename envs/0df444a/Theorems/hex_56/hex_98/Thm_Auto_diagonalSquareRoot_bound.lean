-- Prove2me | Theorems.hex_56.hex_98.Thm_Auto_diagonalSquareRoot_bound
-- name    : Auto.diagonalSquareRoot_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:14:26.647914+00:00
-- url     : https://prove2.me/theorems/56980ba6-e93c-579f-83d2-86bddcc91b17
-- title:
--   Auto: diagonal Square Root bound
-- statement:
--   **Proposition (diagonal square root).**
--
--   For $t_0,t_1\in\mathbb{R}$ with $0<2t_0\le t_1$ define
--
--   $$
--   s = \mathcal{F}^{-1}(\xi\mapsto \sqrt{\mathfrak{g}(t_0 \xi)- \mathfrak{g}(t_1 \xi)}),
--   $$
--
--   where the function under the square root is nonnegative. Then
--
--   $s\in W_0(\mathbb{R})$.
--
--   For all $N\in \mathbb N$ with $N\geq 1$ and $x\in \mathbb{R}$, the following estimate holds:
--
--   $$
--   |s(x)|\le  C_{\text{diagonal square root},N} ( \left\langle x\right\rangle^N_{(t_0)}+
--       \left\langle x\right\rangle^2_{(t_1)}),
--   $$
--
--   where
--   $C_{\text{diagonal square root},N}=\sqrt{2}\max(C_{\text{Gaussian bump decay},0,N},
--   C_{\text{Gaussian bump decay},0,2}C_{\text{square root of Gaussian decay}}C_{\text{two bump
--   estimate},2,2})$.
--
--   See also `Auto.diagonalSquareRoot`,
--   `Auto.diagonalSquareRoot_memW0`,
--   `Auto.gaussianBumpDecay`,
--   `Auto.sqrtGaussianDecay`,
--   `Auto.twoBumpEstimate`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L8594-L8670
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L8594-L8670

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

theorem Auto.diagonalSquareRoot_bound (N : ℕ) (_hN : 1 ≤ N) {t₀ t₁ : ℝ}
    (ht : 0 < 2 * t₀) (hscale : 2 * t₀ ≤ t₁) (x : ℝ) :
    |diagonalSquareRoot t₀ t₁ x| ≤ C_diagonalSquareRoot N *
      (scaledBracketBump N t₀ x + scaledBracketBump 2 t₁ x) := by sorry
