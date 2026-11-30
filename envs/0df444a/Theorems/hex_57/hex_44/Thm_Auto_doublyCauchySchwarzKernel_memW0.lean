-- Prove2me | Theorems.hex_57.hex_44.Thm_Auto_doublyCauchySchwarzKernel_memW0
-- name    : Auto.doublyCauchySchwarzKernel_memW0
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:38:51.284264+00:00
-- url     : https://prove2.me/theorems/57444736-ef4c-5f8b-a176-61f1b22b08ba
-- title:
--   Auto: doubly Cauchy Schwarz Kernel mem W0
-- statement:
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
--   See also `Auto.cauchySchwarzLift_memW0`,
--   `Auto.cauchySchwarzAtNMinusOne_bound`,
--   `Auto.cauchySchwarzAtNMinusOne`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L1048-L1056
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L1048-L1056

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

theorem Auto.doublyCauchySchwarzKernel_memW0 (n J : ℕ) (_hn : 1 ≤ n) (_hJ : 1 ≤ J)
    (rho : Fin J → MKernel (n - 1)) (phi : Fin J → ℝ → ℝ)
    (hrho : ∀ j, MemW0 (rho j)) (hphi : ∀ j, MemW0 (phi j)) (i : Fin (n - 1)) :
    MemW0 (doublyCauchySchwarzKernel rho phi i) := by sorry
