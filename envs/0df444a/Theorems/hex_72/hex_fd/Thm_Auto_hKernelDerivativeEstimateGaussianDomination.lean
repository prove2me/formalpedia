-- Prove2me | Theorems.hex_72.hex_fd.Thm_Auto_hKernelDerivativeEstimateGaussianDomination
-- name    : Auto.hKernelDerivativeEstimateGaussianDomination
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:08:25.656246+00:00
-- url     : https://prove2.me/theorems/72fd7f7d-ef67-50e4-88bc-4303934cbccb
-- title:
--   Auto: h Kernel Derivative Estimate Gaussian Domination
-- statement:
--   **Proposition (Kernel derivative estimate for Gaussian domination).**
--
--   Let $\gamma=(k,u,a)\in \Gamma$ and let $i\in [k)$.
--   There exists a finite multiset $\mathcal{P}\subset B_{\mathrm{dist}}(a_i^1,\Delta_\gamma)^2\times
--   [2)$ with $\#\mathcal{P}\le 6$ and for every $v\in \mathbb{R}^2$ and $j\in\mathbb{Z}$,
--
--   $$
--   |(\partial_0+\partial_1)(H_\gamma)_{i,j}(v)| \le C_{\text{Kernel derivative estimate for Gaussian
--   domination}} \sum_{(t_0,t_1,u)\in\mathcal{P}} (t_0(j)^{-1} + t_1(j)^{-1}) \langle (W_u
--   v)_0\rangle_{(t_0(j))}^2 \langle (W_u v)_1\rangle_{(t_1(j))}^2,
--   $$
--
--   where $
--   C_{\text{Kernel derivative estimate for Gaussian domination}}
--   =
--   4C_{\text{diagonal square root},2}
--   C_{\text{derivative of diagonal square root},2}
--   +
--   2C_{\text{Gaussian bump decay},0,2}
--   C_{\text{Gaussian bump decay},1,2}.
--   $
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L2374-L2412
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L2374-L2412

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section

theorem Auto.hKernelDerivativeEstimateGaussianDomination {n : ℕ}
    (γ : GeometricParameters n) (i : Fin γ.k) :
    ∃ P : Multiset (SequencePair × Fin 2), aux_HKernelDerivativeGaussianBound γ i P := by sorry
