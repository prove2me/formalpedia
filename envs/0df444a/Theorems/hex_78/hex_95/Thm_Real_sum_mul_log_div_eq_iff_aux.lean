-- Prove2me | Theorems.hex_78.hex_95.Thm_Real_sum_mul_log_div_eq_iff_aux
-- name    : Real.sum_mul_log_div_eq_iff_aux
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-22T14:27:46.068805+00:00
-- url     : https://prove2.me/theorems/78954c16-0732-4c9a-a6c6-91b6508c3979
-- title:
--   Real: sum mul log div eq iff aux
-- statement:
--   If equality holds in the previous bound, then $a_s=r\cdot b_s$ for every $s\in S$,
--   for some
--   constant $r\in \mathbb{R}$. Auxiliary version assuming the `b i` are positive.
--
--   Source: https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/ZhangYeungInequality/PFR/Mathlib/Analysis/SpecialFunctions/NegMulLog.lean#L85-L111
-- source:
--   https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/ZhangYeungInequality/PFR/Mathlib/Analysis/SpecialFunctions/NegMulLog.lean#L85-L111

module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Definitions.hex_3c.hex_10.Def_LeanPool_ZhangYeungInequality_PFR_Mathlib_Analysis_SpecialFunctions_NegMulLog
set_option autoImplicit true
@[expose] public section
public section
open scoped ENNReal NNReal Topology
open Real
variable {ι : Type*} {s : Finset ι} {w : ι → ℝ} {p : ι → ℝ}

theorem Real.sum_mul_log_div_eq_iff_aux {a b : ι → ℝ} (ha : ∀ i ∈ s,
  0 ≤ a i) (hb : ∀ i ∈ s, 0 < b i)
    (heq : ∑ i ∈ s, a i * log (a i / b i) = (∑ i ∈ s, a i) * log ((∑ i ∈ s,
      a i) / ∑ i ∈ s, b i)) :
    ∃ r, ∀ i ∈ s, a i = r * (b i) := by sorry
