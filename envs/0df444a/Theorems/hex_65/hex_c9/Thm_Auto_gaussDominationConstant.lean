-- Prove2me | Theorems.hex_65.hex_c9.Thm_Auto_gaussDominationConstant
-- name    : Auto.gaussDominationConstant
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:31:34.923029+00:00
-- url     : https://prove2.me/theorems/65c97473-06dd-5db0-905b-d8e8be549407
-- title:
--   Auto: gauss Domination Constant
-- statement:
--   **Lemma (constant $C_{\text{Gaussian domination, combined},2}$).**
--
--   We have
--
--   $$
--   C_{\text{Gaussian domination, near case}}<2^{117},
--   $$
--
--   $$
--   C_{\text{Gaussian domination, far case}}<2^{153},
--   $$
--
--   and
--
--   $$
--   C_{\text{Gaussian domination, intermediate case}}<2^{110}.
--   $$
--
--   In particular,
--
--   $$
--   \max\bigl(C_{\text{Gaussian domination, near case}},C_{\text{Gaussian domination, far
--   case}},C_{\text{Gaussian domination, intermediate case}}\bigr)
--   \le C_{\text{Gaussian domination, combined},2}.
--   $$
--
--   Thus Proposition `Auto.gaussianDominationCombined` holds with the claimed constant in (`Gaussian
--   domination main estimate`).
--
--   See also `Auto.gaussDominationCase1`,
--   `Auto.gaussDominationCase2`, and
--   `Auto.gaussDominationCase3`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L2665-L2675
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L2665-L2675

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section

theorem Auto.gaussDominationConstant :
    C_gaussDominationCase1 < (2 : ℝ) ^ (117 : ℕ) ∧
      C_gaussDominationCase2 < (2 : ℝ) ^ (153 : ℕ) ∧
      C_gaussDominationCase3 < (2 : ℝ) ^ (110 : ℕ) ∧
      max C_gaussDominationCase1
          (max C_gaussDominationCase2 C_gaussDominationCase3) ≤
        C_gaussianDominationCombined := by sorry
