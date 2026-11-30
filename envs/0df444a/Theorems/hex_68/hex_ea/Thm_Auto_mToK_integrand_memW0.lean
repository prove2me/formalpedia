-- Prove2me | Theorems.hex_68.hex_ea.Thm_Auto_mToK_integrand_memW0
-- name    : Auto.mToK_integrand_memW0
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:11:57.103364+00:00
-- url     : https://prove2.me/theorems/68ea7578-4609-4ca5-815a-ed447f15381f
-- title:
--   Auto: m To K integrand mem W0
-- statement:
--   **Proposition ($M$ to $K$).**
--
--   Let $k\in\mathbb{N}$ satisfy $1\le k\le n$. Let $M\in W_0((\mathbb{R}^2)^k)$.
--   Define for $z\in \mathbb{R}^{k+1}$,
--
--   $$
--   K_k(M)(z)=\int_{\mathbb{R}^{k-1}}  M((z_{l}+p_{l},p_{l})_{l\in [k-1)},
--       z_{k-1}+z_{k}-\Sigma(p),z_{k}-\Sigma(p))\,dp.
--   $$
--
--   The integrand is in $W_0(\mathbb{R}^{k-1})$ for every $z\in\mathbb{R}^{k+1}$.
--   The argument of $M$ is identified with an element of $(\mathbb{R}^2)^{k}$.
--   Then $K_k(M)\in W_0(\mathbb{R}^{k+1})$ and
--
--   $$
--   \|K_k(M)\|_1 \le \|M\|_1.
--   $$
--
--   See also `Auto.mToK`, `Auto.mToK_memW0`,
--   `Auto.mToK_eLpNorm_one_le`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L466-L486
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L466-L486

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

theorem Auto.mToK_integrand_memW0 (n k : ℕ) (hk : 1 ≤ k) (_hkn : k ≤ n) (M : MKernel k)
    (hM : MemW0 M) (z : RealVector k × ℝ) :
    MemW0 (fun p : RealVector (k - 1) => M (mToKPoint k hk z p)) := by sorry
