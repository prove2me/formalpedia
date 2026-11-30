-- Prove2me | Theorems.hex_81.hex_03.Thm_Auto_cauchySchwarzLift_memW0
-- name    : Auto.cauchySchwarzLift_memW0
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:37:39.370122+00:00
-- url     : https://prove2.me/theorems/8103fb4c-f775-50c2-9105-76847c4d40d6
-- title:
--   Auto: cauchy Schwarz Lift mem W0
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
--   **Proposition (Cauchy-Schwarz at $n-1$).**
--
--   Let $J\in\mathbb{N}$ with $J\ge1$ and, for $j\in [J)$, let
--   $\rho_j\in W_0((\mathbb{R}^2)^{n-1})$  and $\varphi_j\in W_0(\mathbb{R})$ be real valued.
--   Let $i \in [n-1)$.
--   Define
--
--   $$
--       M=\sum_{j\in [J)} \rho_j *_{e_i^0+e_i^1} (\varphi_j * \varphi_j),
--   $$
--
--   and for $y\in (\mathbb{R}^2)^n$,
--
--   $$
--       \tilde{M}(y)=\sum_{j\in [J)} |\rho_j(y_{[n-1)})| \varphi_j^{\otimes 2}(y_{n-1}).
--   $$
--
--   Then $M\in W_0((\mathbb{R}^2)^{n-1})$ and $\tilde{M}\in W_0((\mathbb{R}^2)^n)$ and for all
--   $\mathbf{F}\in\mathfrak{F}$
--
--   $$
--   |\Lambda_{n-1}(M)(\mathbf{F})| \le
--   \sup_{\mathbf{\tilde{F}}\in\mathfrak{F}}|\Lambda_{n}(\tilde{M})(\mathbf{\tilde{F}})|.
--   $$
--
--   See also `Auto.cauchySchwarzKernel_memW0`,
--   `Auto.cauchySchwarzAtK_bound`,
--   `Auto.doublyCauchySchwarzKernel_memW0`,
--   `Auto.cauchySchwarzAtNMinusOne_bound`,
--   `Auto.cauchySchwarzAtNMinusOne`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L900-L907
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L900-L907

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

theorem Auto.cauchySchwarzLift_memW0 (k J : ℕ) (rho : Fin J → MKernel k)
    (phi : Fin J → ℝ → ℝ) (hrho : ∀ j, MemW0 (rho j))
    (hphi : ∀ j, MemW0 (phi j)) :
    MemW0 (cauchySchwarzLift rho phi) := by sorry
