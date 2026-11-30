-- Prove2me | Theorems.hex_74.hex_12.Thm_Auto_doublyCancellativeKernel_memW0
-- name    : Auto.doublyCancellativeKernel_memW0
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:10:54.548898+00:00
-- url     : https://prove2.me/theorems/7412f1d3-7164-4a48-94f3-2478f74e1691
-- title:
--   Auto: doubly Cancellative Kernel mem W0
-- statement:
--   **Proposition (doubly cancellative Cauchy-Schwarz, $k=n-1$).**
--
--   Let $J\ge 1$ be an integer. For $(\rho_j)_{j\in[J)}\subset W_0(\mathbb{R}^n)$ and
--   $(\phi_j)_{j\in [J)}\subset W_0(\mathbb{R})$ define for $u\in \mathbb{R}^n$,
--
--   $$
--   K(u)=\sum_{j\in [J)}\int_{\mathbb{R}^2} \rho_j(u_{[n-1)}, u_{n-1}-r-s) \phi_j(r) \phi_j(s) \, ds
--       dr\, .
--   $$
--
--   Then $K\in W_0(\mathbb{R}^n)$.
--   For $u\in\mathbb{R}^{n+1}$ let
--
--   $$
--   \tilde{K}(u)=\sum_{j\in [J)}\int_\mathbb{R} |\rho_j|(u_{[n-1)}, u_{n}-q) \phi_j(u_{n-1}+q) \phi_j(q)
--       \, dq\, .
--   $$
--
--   Then $\tilde{K}\in W_0(\mathbb{R}^{n+1})$ and for all $\mathbf{F}\in\mathfrak{F}$,
--
--   $$
--   |\Theta_{n-1}(K)(\mathbf{F})| \le \sup_{\mathbf{\tilde{F}}\in\mathfrak{F}}
--       |\Theta_{n}(\tilde{K})(\mathbf{\tilde{F}})|.
--   $$
--
--   See also `Auto.doublyCancellativeLift_memW0`,
--   `Auto.doublyCancellativeCauchySchwarz_bound`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L7406-L7413
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L7406-L7413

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

theorem Auto.doublyCancellativeKernel_memW0 (n J : ℕ) (_hn : 1 ≤ n) (_hJ : 1 ≤ J)
    (rho : Fin J → KKernel (n - 1)) (phi : Fin J → ℝ → ℝ)
    (hrho : ∀ j, MemW0 (rho j)) (hphi : ∀ j, MemW0 (phi j)) :
    MemW0 (doublyCancellativeKernel n J rho phi) := by sorry
