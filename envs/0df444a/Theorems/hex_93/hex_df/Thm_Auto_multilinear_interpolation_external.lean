-- Prove2me | Theorems.hex_93.hex_df.Thm_Auto_multilinear_interpolation_external
-- name    : Auto.multilinear_interpolation_external
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:39:21.833001+00:00
-- url     : https://prove2.me/theorems/93dfe225-08bc-5007-a81d-3136e5b32b72
-- title:
--   Auto: multilinear interpolation external
-- statement:
--   **External theorem (Multilinear interpolation).**
--
--   Let $m,n\ge 1$ be integers, let $(X_i,\mu_i)$ and $(Y,\nu)$ be measure spaces, let $p\in[1,\infty]$,
--   and let $T$ be an $n$-linear map on $n$-tuples of complex-valued simple functions with values in
--   $L^p(Y)$. For $a\in[m)$ and $i\in[n)$, let $q_{a,i}\in[1,\infty]$, and assume
--
--   $$
--   \|T(f_0,\ldots,f_{n-1})\|_{L^p(Y)}\le A_a\prod_{i\in[n)}\|f_i\|_{L^{q_{a,i}}(X_i)}.
--   $$
--
--   Let $\theta_a\ge 0$ satisfy $\sum_{a\in[m)}\theta_a=1$, and define $p_i\in[1,\infty]$ by
--
--   $$
--   \tfrac1{p_i}=\sum_{a\in[m)}\tfrac{\theta_a}{q_{a,i}}.
--   $$
--
--   Then $T$ extends to an $n$-linear map from $\prod_{i\in[n)}L^{p_i}(X_i)$ to $L^p(Y)$ and
--
--   $$
--   \|T(f_0,\ldots,f_{n-1})\|_{L^p(Y)}\le
--   \prod_{a\in[m)}A_a^{\theta_a}\prod_{i\in[n)}\|f_i\|_{L^{p_i}(X_i)}.
--   $$
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L5152-L5265
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L5152-L5265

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

theorem Auto.multilinear_interpolation_external {n : ℕ} (hn : 2 ≤ n)
    (p : Fin n → ℝ≥0∞) (hp : ∀ i, 1 ≤ p i)
    (hpoly : (fun i ↦ ((p i)⁻¹).toReal) ∈ endpointPolytope n)
    (J : ℕ) (hJ : 0 < J) (t : Fin (J + 1) → ℝ)
    (_ht : StrictMono t) (htpos : ∀ j, 0 < t j)
    (hendpoint : ∀ (π : Equiv.Perm (Fin n))
        (g : Fin n → SchwartzMap (rteRealVector n) ℝ),
      endpointEnergy J t unitIntervalKernel (fun i x ↦ g i x) ≤
        ENNReal.ofReal ((2 : ℝ) ^ 666) * ENNReal.ofReal (jumpGrowth n J) *
          ∏ i, eLpNorm (g i) (mainEndpointExponent n (π i)) volume ^ 2) :
    (∀ f : Fin n → rteRealVector n → ℂ, (∀ i, MemLp (f i) (p i) volume) →
      complexEndpointEnergy J t unitIntervalKernel f ≤
        ENNReal.ofReal (C_interpolated_real_variable_estimate n) *
          ENNReal.ofReal (jumpGrowth n J) *
            ∏ i, eLpNorm (f i) (p i) volume ^ 2) ∧
    (∀ f : Fin n → rteRealVector n → ℝ, (∀ i, MemLp (f i) (p i) volume) →
      endpointEnergy J t unitIntervalKernel f ≤
        ENNReal.ofReal (C_interpolated_real_variable_estimate n) *
          ENNReal.ofReal (jumpGrowth n J) *
            ∏ i, eLpNorm (f i) (p i) volume ^ 2) := by sorry
