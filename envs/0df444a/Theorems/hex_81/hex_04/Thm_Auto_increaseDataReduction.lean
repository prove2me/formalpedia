-- Prove2me | Theorems.hex_81.hex_04.Thm_Auto_increaseDataReduction
-- name    : Auto.increaseDataReduction
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:32:39.627503+00:00
-- url     : https://prove2.me/theorems/81049dc1-2b29-541a-92bd-197834a45d8c
-- title:
--   Auto: increase Data Reduction
-- statement:
--   **Proposition (increase data - reduction variant).**
--
--   Let $a\in A$ and let $\mathcal P$, $(M_j)_{j\in \mathbb{Z}}$, and
--   $(N_{h,j})_{h\in\mathbb{N},j\in\mathbb{Z}}$ be as in Proposition
--   `Auto.increaseDataBracketDomination`.
--    For $j\in \mathbb{Z}$ and $y\in (\mathbb{R}^2)^2$ let
--
--   $$
--   \tilde{M}_{h,j}(y) = |N_{h,j}(y_0)| (\sigma_{h,j}^{\otimes2})(y_1).
--   $$
--
--   Then with $\mathbf{\tilde{M}}_h=(\tilde{M}_{h,j})_{j\in \mathbb{Z}}$,
--
--   $$
--   \|\mathbf{\tilde{M}}_h\|_{\rm M(2)}\le C_{\text{increase data - reduction variant}} 2^{-h/4}
--   $$
--
--   where $C_{\text{increase data - reduction variant}} = 2^{22}C_{\text{induct positive terms
--   theorem}}C_{\text{Gaussian domination - reduction variant}}C_{\text{bracket domination -
--   reduction variant},0}$
--
--   See also `Auto.increaseDataReduction`,
--   `Auto.inductPositiveTermsTheorem`,
--   `Auto.increaseDataGaussianExpansion`,
--   `Auto.increaseDataBracketDomination`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L7213-L7273
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L7213-L7273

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

theorem Auto.increaseDataReduction {n : ℕ} (hn : 2 ≤ n) (D : ReductionData) (h : ℕ) :
    kernelSequenceSeminorm n 2 (by omega) hn
      (fun j => reductionMajorantKernel n D h j) ≤
      ENNReal.ofReal (C_increaseDataReduction * Real.rpow 2 (-(h : ℝ) / 4)) := by sorry
