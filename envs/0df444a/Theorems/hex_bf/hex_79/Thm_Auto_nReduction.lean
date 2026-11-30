-- Prove2me | Theorems.hex_bf.hex_79.Thm_Auto_nReduction
-- name    : Auto.nReduction
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:22:00.311259+00:00
-- url     : https://prove2.me/theorems/bf791194-806e-5351-bbf7-18287fc38880
-- title:
--   Auto: n Reduction
-- statement:
--   **Lemma.**
--
--   Let $a\in A$ and let $\mathcal P$, $(M_j)_{j\in \mathbb{Z}}$, and $(N_{h,j})_{h\in \mathbb{N},j\in
--   \mathbb{Z}}$,  be as in Proposition `Auto.increaseDataBracketDomination`.
--
--   Then for each $h\in \mathbb{N}$ and $j\in \mathbb{Z}$,   $N_{h,j}\in W_0(\mathbb{R}^2)$ and
--
--   $$
--       \|N_{h,j}\|_1\leq  C_{\text{lem:N-reduction}}
--   $$
--
--   with $C_{\text{lem:N-reduction}} = 2^9C_{\rho\text{ kernels - reduction variant}}$
--
--   See also `Auto.nReduction`,
--   `Auto.rhoKernelsReduction`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L6005-L6052
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L6005-L6052

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section

theorem Auto.nReduction {n : ℕ} (hn : 2 ≤ n) (D : ReductionData) (h : ℕ) (j : ℤ) :
    MemW0 (reductionNKernel n D h j) ∧
      eLpNorm (reductionNKernel n D h j) 1 volume ≤ ENNReal.ofReal C_nReduction := by sorry
