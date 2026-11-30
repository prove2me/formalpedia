-- Prove2me | Theorems.hex_d9.hex_ef.Thm_Auto_cauchySchwarzAtK_bound
-- name    : Auto.cauchySchwarzAtK_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:37:06.811139+00:00
-- url     : https://prove2.me/theorems/d9ef199c-0bab-557b-b3ee-0ef052d40412
-- title:
--   Auto: cauchy Schwarz At K bound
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
--   See also `Auto.cauchySchwarzKernel_memW0`,
--   `Auto.cauchySchwarzLift_memW0`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L2846-L3019
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L2846-L3019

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

theorem Auto.cauchySchwarzAtK_bound
    (n k J : ℕ) (hk : 1 ≤ k) (hkn : k < n - 1) (hJ : 1 ≤ J)
    (rho : Fin J → MKernel k) (phi : Fin J → ℝ → ℝ)
    (hrho : ∀ j, MemW0 (rho j))
    (hphi : ∀ j, MemW0 (phi j)) (i : Fin k)
    (F : Fin n → SchwartzMap (RealVector n) ℝ)
    (hF : F ∈ normalizedFunctionTuples n) :
    |prismForm n k hk (by omega)
      (cauchySchwarzKernel rho phi i) (fun a x => F a x)| ≤
      Real.sqrt |prismForm n (k + 1) (by omega) (by omega)
        (cauchySchwarzLift rho phi) (fun a x => F a x)| *
        Real.sqrt (∑ j, (eLpNorm (rho j) 1 volume).toReal) := by sorry
