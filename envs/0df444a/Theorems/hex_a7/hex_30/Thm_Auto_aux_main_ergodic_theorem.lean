-- Prove2me | Theorems.hex_a7.hex_30.Thm_Auto_aux_main_ergodic_theorem
-- name    : Auto.aux_main_ergodic_theorem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:28:06.449929+00:00
-- url     : https://prove2.me/theorems/a7300305-7a3b-5ff4-8e64-d8e839482819
-- title:
--   Auto: aux main ergodic theorem
-- statement:
--   **Theorem (Main ergodic theorem).**
--
--   Let $n\ge 2$ be an integer and let $r>2^{n-1}$, or $r\ge 2$ if $n=2$. Let $(X,\Sigma,\mu)$ be a
--   $\sigma$-finite measure space, let $(T_l)_{l\in [n)}$ be an $n$-tuple of mutually commuting
--   measure preserving transformations on $X$, and let $\mathbf{f}=(f_l)_{l\in [n)}$ be an $n$-tuple
--   of complex-valued measurable functions on $X$ such that $\|f_l\|_{L^{2n}(X)}<\infty$ for all
--   $l\in[n)$. Then
--
--   $$
--    \| M_{N} (\mathbf{f}) \|_{V_{r}(N\in\mathbb{N},\ N\ge1; L^2(X))}
--   \le C_{\text{main ergodic theorem},n,r}
--    \prod_{l=0}^{n-1} \|f_l\|_{2n},
--   $$
--
--   where for $n=2$,
--   $C_{\text{main ergodic theorem},2,r}=2^{344}$,
--   and, for $n\ge3$,
--   $C_{\text{main ergodic theorem},n,r}=2^{4n+337}
--   \left(\tfrac{r}{r-2^{n-1}}\right)^{1/r}$.
--
--   For the displayed named constant, see `Auto.aux_main_ergodic_theorem`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L5904-L6047
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L5904-L6047

module
public import Definitions.hex_0a.hex_fb.Def_LeanNct_Defs
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_c1.hex_9f.Def_LeanNct_Auto_CalderonTransference
public import Definitions.hex_48.hex_21.Def_LeanNct_Auto_MultilinearInterpolation
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Data.Fin.Tuple.Sort
public import Definitions.hex_a2.hex_9a.Def_LeanNct_Auto_RealToErgodic
set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section

theorem Auto.aux_main_ergodic_theorem {X : Type u} [MeasurableSpace X]
    {μ : Measure X} [SigmaFinite μ] {n : ℕ} (hn : 2 ≤ n)
    (S : aux_ErgodicSystem X μ n) (f : Fin n → X → ℂ)
    (hf : ∀ i, MemLp (f i) (2 * n : ℝ≥0∞) μ) {r : ℝ}
    (hr : (n = 2 ∧ 2 ≤ r) ∨
      (3 ≤ n ∧ (2 : ℝ) ^ ((n : ℝ) - 1) < r)) :
    aux_naturalVariationSeminorm (aux_ergodicAverageLp (by omega) S f hf) r ≤
      ENNReal.ofReal
        (C_main_ergodic_theorem n r *
          (∏ i, (eLpNorm (f i) (2 * n : ℝ≥0∞) μ).toReal)) := by sorry
