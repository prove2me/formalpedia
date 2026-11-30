-- Prove2me | Theorems.hex_bb.hex_fa.Thm_Auto_prismBLInequality
-- name    : Auto.prismBLInequality
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:16:43.190056+00:00
-- url     : https://prove2.me/theorems/bbfa35f5-8385-5a5e-8672-6d7300f19240
-- title:
--   Auto: prism BLInequality
-- statement:
--   **Proposition (prism BL inequality).**
--
--   Let $k\in\mathbb{N}$ satisfy $1\le k\le n$ and $K\in W_0(\mathbb{R}^{k+1})$ and $\mathbf{F}\in
--   \mathfrak{F}$. Then
--
--   $$
--      |\Theta_k(K)(\mathbf{F})| \le \|K\|_1.
--   $$
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L2860-L3025
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L2860-L3025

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

theorem Auto.prismBLInequality (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (K : KKernel k) (hK : MemW0 K)
    (F : Fin n → SchwartzMap (RealVector n) ℝ)
    (hF : F ∈ normalizedFunctionTuples n) :
    ‖prismBrascampLiebForm n k hk hkn K (fun i x => F i x)‖ₑ ≤ eLpNorm K 1 volume := by sorry
