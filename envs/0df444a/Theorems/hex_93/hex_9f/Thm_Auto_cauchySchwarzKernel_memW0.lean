-- Prove2me | Theorems.hex_93.hex_9f.Thm_Auto_cauchySchwarzKernel_memW0
-- name    : Auto.cauchySchwarzKernel_memW0
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T16:47:21.607784+00:00
-- url     : https://prove2.me/theorems/939f87d8-e2b2-50a4-a36d-cea07fe1e25a
-- title:
--   Auto: cauchy Schwarz Kernel mem W0
-- statement:
--   **Proposition (Cauchy-Schwarz at $k$).**
--
--   Let $k,J\in\mathbb{N}$ with $1\le k<n-1$ and $J\ge1$. For $j\in[J)$, let $\rho_j\in
--   W_0((\mathbb{R}^2)^k)$ and let $\varphi_j\in W_0(\mathbb{R})$ be real valued. Let $i\in[k)$. Let
--   $M\in W_0((\mathbb{R}^2)^k)$ and $\widetilde M\in W_0((\mathbb{R}^2)^{k+1})$ be defined by
--
--   $$
--   M=\sum_{j\in[J)}\rho_j*_{e_i^0+e_i^1}\varphi_j,
--   $$
--
--   and, for $y\in(\mathbb{R}^2)^{k+1}$,
--
--   $$
--   \widetilde M(y)=\sum_{j\in[J)}|\rho_j(y_{[k)})|\varphi_j^{\otimes2}(y_k).
--   $$
--
--   Then for all $\mathbf{F}\in\mathfrak F$,
--
--   $$
--   |\Lambda_k(M)(\mathbf{F})|
--   \le
--   |\Lambda_{k+1}(\widetilde M)(\mathbf{F})|^{1/2}
--   \Big(\sum_{j\in[J)}\|\rho_j\|_1\Big)^{1/2}.
--   $$
--
--   See also `Auto.cauchySchwarzLift_memW0`,
--   `Auto.cauchySchwarzAtK_bound`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L1008-L1016
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L1008-L1016

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem Auto.cauchySchwarzKernel_memW0 (n k J : ℕ) (_hk : 1 ≤ k) (_hkn : k < n - 1)
    (_hJ : 1 ≤ J) (rho : Fin J → MKernel k) (phi : Fin J → ℝ → ℝ)
    (hrho : ∀ j, MemW0 (rho j))
    (hphi : ∀ j, MemW0 (phi j)) (i : Fin k) :
    MemW0 (cauchySchwarzKernel rho phi i) := by sorry
