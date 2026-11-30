-- Prove2me | Theorems.hex_bf.hex_86.Thm_Auto_positivityKernel_nonnegative
-- name    : Auto.positivityKernel_nonnegative
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:39:20.869066+00:00
-- url     : https://prove2.me/theorems/bf86f22b-f285-58f4-ac96-788899e8686e
-- title:
--   Auto: positivity Kernel nonnegative
-- statement:
--   **Proposition (Positivity).**
--
--   Let $1\le k\le n-1$. Let $\rho\in W_0(\mathbb{R}^{k+1})$ be non-negative and
--   $\phi\in W_0(\mathbb{R})$. Set for $u\in\mathbb{R}^{k+2}$ and $i\in [k+1)$
--
--   $$
--       K(u)=\int_\mathbb{R} \rho(u_{[k+1)\setminus i}, u_{k+1}-q) \phi(u_{i}+q) \phi(q) \, dq\, .
--   $$
--
--   Then $K\in W_0(\mathbb{R}^{k+2})$ and for all $\mathbf{F}\in\mathfrak{F}$
--
--   $$
--       \Theta_{k+1}(K)(\mathbf{F})\ge 0\, .
--   $$
--
--   See also `Auto.positivityKernel_memW0`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L9885-L9896
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L9885-L9896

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

theorem Auto.positivityKernel_nonnegative
    (n k : ℕ) (hk : 1 ≤ k) (hkn : k + 1 ≤ n)
    (rho : KKernel k) (hrho : MemW0 rho) (hrho_nonneg : ∀ u, 0 ≤ rho u)
    (phi : ℝ → ℝ) (hphi : MemW0 phi) (i : Fin (k + 1))
    (F : Fin n → SchwartzMap (RealVector n) ℝ)
    (_hF : F ∈ normalizedFunctionTuples n) :
    0 ≤ prismBrascampLiebForm n (k + 1) (by omega) hkn
      (positivityKernel k rho phi i) (fun j x => F j x) := by sorry
