-- Prove2me | Theorems.hex_77.hex_c4.Thm_Auto_singlyCancellativeCauchySchwarz_bound
-- name    : Auto.singlyCancellativeCauchySchwarz_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:25:37.572502+00:00
-- url     : https://prove2.me/theorems/77c472c4-950d-51cf-a853-d3babcd14ecd
-- title:
--   Auto: singly Cancellative Cauchy Schwarz bound
-- statement:
--   **Proposition (singly cancellative Cauchy-Schwarz).**
--
--   Let $J\ge 1$ and $1\le k<n$ be integers. For
--   $(\rho_j)_{j\in [J)}\subset W_0(\mathbb{R}^{k+1})$, and
--   $(\phi_j)_{j\in [J)}\subset W_0(\mathbb{R})$, define, for $u\in \mathbb{R}^{k+1}$,
--
--   $$
--       K(u)=\sum_{j\in[J)}\int_\mathbb{R} \rho_j(u_{[k)},u_k-q)\phi_j(q)\,dq\,.
--   $$
--
--   Then $K\in W_0(\mathbb{R}^{k+1})$ by Proposition `Auto.exists_brascamp_lieb_memW0`.
--   For $u\in \mathbb{R}^{k+2}$, define
--
--   $$
--       \tilde{K}(u)=\sum_{j\in[J)}\int_\mathbb{R}
--       |\rho_j|(u_{[k)},u_{k+1}-q)\phi_j(u_k+q)\phi_j(q)\,dq\, .
--   $$
--
--   Then $\tilde{K}\in W_0(\mathbb{R}^{k+2})$.
--   Moreover, for all $\mathbf{F}\in\mathfrak{F}$,
--
--   $$
--       |\Theta_k(K)(\mathbf{F})|^2
--       \le \Theta_{k+1}(\tilde{K})(\mathbf{F})\sum_{j\in[J)}\|\rho_j\|_1\, .
--   $$
--
--   See also `Auto.singlyCancellativeKernel_memW0`,
--   `Auto.singlyCancellativeLift_memW0`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L6855-L6940
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L6855-L6940

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section

theorem Auto.singlyCancellativeCauchySchwarz_bound
    (n k J : ℕ) (hJ : 1 ≤ J) (hk : 1 ≤ k) (hkn : k < n)
    (rho : Fin J → KKernel k) (phi : Fin J → ℝ → ℝ)
    (hrho : ∀ j, MemW0 (rho j)) (hphi : ∀ j, MemW0 (phi j))
    (F : Fin n → SchwartzMap (RealVector n) ℝ)
    (hF : F ∈ normalizedFunctionTuples n) :
    |prismBrascampLiebForm n k hk hkn.le
      (singlyCancellativeKernel k J rho phi) (fun i x => F i x)| ^ 2 ≤
      prismBrascampLiebForm n (k + 1) (by omega) (by omega)
        (singlyCancellativeLift k J rho phi) (fun i x => F i x) *
          ∑ j : Fin J, (eLpNorm (rho j) 1 volume).toReal := by sorry
