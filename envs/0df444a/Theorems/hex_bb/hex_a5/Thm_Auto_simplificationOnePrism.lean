-- Prove2me | Theorems.hex_bb.hex_a5.Thm_Auto_simplificationOnePrism
-- name    : Auto.simplificationOnePrism
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:16:55.093315+00:00
-- url     : https://prove2.me/theorems/bba534ab-5b45-5695-998d-81eb94635ca9
-- title:
--   Auto: simplification One Prism
-- statement:
--   **Proposition (simplification 1 prism).**
--
--   Let $K\in W_0(\mathbb{R}^{n+1})$. If for all $z\in \mathbb{R}^{n+1}$ we have
--
--   $$
--           \int_\mathbb{R} K(z+qe_n)\, dq=0\, ,
--   $$
--
--   then for all $\mathbf{F}\in \mathfrak{F}$,
--
--   $$
--            \Theta_n(K)(\mathbf{F})= 0\, .
--   $$
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L3062-L3099
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L3062-L3099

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

theorem Auto.simplificationOnePrism (n : ℕ) (hn : 1 ≤ n) (K : KKernel n) (_hK : MemW0 K)
    (hzero : ∀ z : RealVector n × ℝ, ∫ q : ℝ, K (z.1, z.2 + q) = 0)
    (F : Fin n → SchwartzMap (RealVector n) ℝ) (_hF : F ∈ normalizedFunctionTuples n) :
    prismBrascampLiebForm n n hn le_rfl K (fun i x => F i x) = 0 := by sorry
