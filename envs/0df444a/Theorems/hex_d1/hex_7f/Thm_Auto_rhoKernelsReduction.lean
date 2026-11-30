-- Prove2me | Theorems.hex_d1.hex_7f.Thm_Auto_rhoKernelsReduction
-- name    : Auto.rhoKernelsReduction
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:20:24.648936+00:00
-- url     : https://prove2.me/theorems/d17ffa53-e50d-52de-aac6-99d5e19ef49d
-- title:
--   Auto: rho Kernels Reduction
-- statement:
--   **Lemma ($\rho$ kernels - reduction variant).**
--
--   Let $a\in A$. For $h\in\mathbb{N}$ with $h\ge1$ and $j\in\mathbb{Z}$, define
--
--   $$
--   \lambda_{h,j}^-=2^{h-1}a(j),
--   $$
--
--   and, for $j\in\mathbb{Z}$, define
--
--   $$
--   \lambda_{0,j}^-=a(j-1).
--   $$
--
--   For $h\in\mathbb{N}$ and $j\in\mathbb{Z}$, define
--
--   $$
--   \lambda_{h,j}^+=2^ha(j).
--   $$
--
--   For $h\in\mathbb{N}$ and $j\in\mathbb{Z}$, also define
--
--   $$
--   \mu_{h,j}^-=2^ha(j-1),
--   \qquad
--   \mu_{h,j}^+=2^ha(j).
--   $$
--
--   Let $\rho_{h,j}$ be the function whose Fourier transform is
--
--   $$
--   \widehat{\rho_{h,j}}(\zeta)
--   =
--   \bigl(
--   \widehat\Phi(\lambda_{h,j}^-\zeta)
--   -
--   \widehat\Phi(\lambda_{h,j}^+\zeta)
--   \bigr)
--   \bigl(
--   \mathfrak{g}(\mu_{h,j}^-\zeta)
--   -
--   \mathfrak{g}(\mu_{h,j}^+\zeta)
--   \bigr)^{-\nu/2}.
--   $$
--
--   Then $\rho_{h,j}\in W_0(\mathbb R)$. Moreover, if $h\geq1$, then, with $\lambda=2^ha(j)$,
--
--   $$
--       |\rho_{h,j}(x+p)-\rho_{h,j}(x)|
--       \leq
--       C_{\rho\text{ kernels - reduction variant}}
--       \min(1,\lambda^{-1}|p|)
--       \left(
--       \langle x+p\rangle_{(\lambda)}^2
--       +
--       \langle x\rangle_{(\lambda)}^2
--       \right),
--   $$
--
--   and if $h\in \mathbb{N}$, then
--
--   $$
--       |\rho_{h,j}(x)|
--       \leq
--       C_{\rho\text{ kernels - reduction variant}}
--       \big(
--       \langle x\rangle_{(\lambda_{h,j}^-)}^2
--       +
--       \langle x\rangle_{(\lambda_{h,j}^+)}^2
--       \big),
--   $$
--
--   where $C_{\rho\text{ kernels - reduction variant}} = 2^{21} (C_{\text{mean value four scale
--   Gaussian kernel estimate},2}+C_{\text{four scale Gaussian kernel estimate},2})$.
--
--   See also `Auto.rhoKernelsReduction`,
--   `Auto.meanFourScaleGaussianKernel`,
--   `Auto.fourScaleGaussianKernel`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L531-L543
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L531-L543

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section

theorem Auto.rhoKernelsReduction {n : ℕ} (hn : 2 ≤ n) (a : ℤ → ℝ)
    (ha : SpacedSequence a) (h : ℕ) (j : ℤ) :
    MemW0 (rhoKernel n a h j) ∧
      (∀ x p : ℝ, 1 ≤ h →
        |rhoKernel n a h j (x + p) - rhoKernel n a h j x| ≤
          C_rhoKernelsReduction * min 1 ((rhoUpperScale a h j)⁻¹ * |p|) *
            (scaledBracketBumpReal 2 (rhoUpperScale a h j) (x + p) +
              scaledBracketBumpReal 2 (rhoUpperScale a h j) x)) ∧
      ∀ x : ℝ, |rhoKernel n a h j x| ≤
        C_rhoKernelsReduction *
          (scaledBracketBumpReal 2 (rhoLowerScale a h j) x +
            scaledBracketBumpReal 2 (rhoUpperScale a h j) x) := by sorry
