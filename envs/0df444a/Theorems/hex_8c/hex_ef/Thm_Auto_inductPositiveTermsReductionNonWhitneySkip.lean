-- Prove2me | Theorems.hex_8c.hex_ef.Thm_Auto_inductPositiveTermsReductionNonWhitneySkip
-- name    : Auto.inductPositiveTermsReductionNonWhitneySkip
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:33:56.469048+00:00
-- url     : https://prove2.me/theorems/8cefcc9b-7bb3-5edf-a068-6958be626116
-- title:
--   Auto: induct Positive Terms Reduction Non Whitney Skip
-- statement:
--   **Proposition (induct positive terms - reduction variant, non-Whitney, skip terms).**
--
--   Let $a\in A$ and let
--
--   $$
--   \tilde{M}_j=({\phi}_{0,a(2j)}-{\phi}_{1,a(2j+1)})^{\otimes 2}.
--   $$
--
--   Then with $\tilde{\mathbf{M}}=(\tilde{M}_j)_{j\in \mathbb{Z}}$,
--
--   $$
--   \|\tilde{\mathbf{M}}\|_{\rm M(1)}\le C_{\text{induct positive terms - reduction variant,
--   non-Whitney, skip terms}},
--   $$
--
--   where $C_{\text{induct positive terms - reduction variant, non-Whitney, skip terms}}= 2^{1-2^{2-n}}
--   C_{\text{induct positive terms - reduction variant, non-Whitney}}$.
--
--   See also `Auto.inductPositiveTermsReductionNonWhitneySkip`,
--   `Auto.inductPositiveTermsReductionNonWhitney`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L3588-L3681
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L3588-L3681

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section

theorem Auto.inductPositiveTermsReductionNonWhitneySkip {n : ℕ} (hn : 2 ≤ n)
    (a : ℤ → ℝ) (ha : SpacedSequence a) (phi0 phi1 : SchwartzMap ℝ ℝ)
    (hpair : uniPair phi0 phi1) :
    kernelSequenceSeminorm n 1 (by omega) (by omega)
      (aux_nonWhitneySkipSequence phi0 phi1 a) ≤
        ENNReal.ofReal (C_inductPositiveTermsReductionNonWhitneySkip n) := by sorry
