-- Prove2me | Theorems.hex_7f.hex_e0.Thm_Auto_calderon_transference_external
-- name    : Auto.calderon_transference_external
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:27:26.468665+00:00
-- url     : https://prove2.me/theorems/7fe0e0b0-8dee-50ad-bd44-3332a3167821
-- title:
--   Auto: calderon transference external
-- statement:
--   **External theorem (Calderón transference principle).**
--
--   Let $n\ge2$, let $p_i\in(1,\infty)$ satisfy $\sum_{i\in[n)}p_i^{-1}=1/2$, and let
--   $g:\mathbb{N}\to[1,\infty)$. Assume that for some $C>0$, every $J\ge1$, every $0<t_0<\cdots<t_J$,
--   and every real-valued $f_i\in L^{p_i}(\mathbb{R}^n)$ satisfy
--
--   $$
--   \sum_{j\in[J)}\|A_{t_{j+1}}(\mathbf1_{[0,1]},\mathbf f)-A_{t_j}(\mathbf1_{[0,1]},\mathbf f)\|_2^2
--   \le Cg(J)\prod_{i\in[n)}\|f_i\|_{p_i}^2.
--   $$
--
--   Then, for every measure space $(X,\Sigma,\mu)$, every family of mutually commuting measure
--   preserving transformations $(T_i)_{i\in[n)}$, every real-valued $f_i\in L^{p_i}(X)$, every $J\ge1$,
--   and every positive integers $N_0<\cdots<N_J$,
--
--   $$
--   \sum_{j\in[J)}\|M_{N_{j+1}}(\mathbf f)-M_{N_j}(\mathbf f)\|_2^2
--   \le C\,C_{\text{Calderón transference principle},n}\,g(J)
--   \prod_{i\in[n)}\|f_i\|_{p_i}^2,
--   $$
--
--   where
--
--   $$
--   C_{\text{Calderón transference principle},n}
--   =
--   2^{4n+6}.
--   $$
--
--   For the displayed named constant, see `Auto.C_calderon_transference_external`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L5580-L5602
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L5580-L5602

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

theorem Auto.calderon_transference_external {n : ℕ} (hn : 2 ≤ n)
    (p : Fin n → ℝ≥0∞) (hp : ∀ i, 1 < p i ∧ p i < ∞)
    (hsum : (∑ i, ((p i)⁻¹).toReal) = 1 / 2) (C : ℝ) (hC : 0 < C) :
    0 < C_calderon_transference_external n ∧ ∀ g : ℕ → ℝ,
      (∀ J, 0 < J → 1 ≤ g J) →
      aux_realVariableJumpBound p C g →
        aux_realErgodicJumpBound.{u} p
          (C_calderon_transference_external n * C) g := by sorry
