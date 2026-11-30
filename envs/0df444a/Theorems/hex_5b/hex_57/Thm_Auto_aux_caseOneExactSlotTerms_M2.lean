-- Prove2me | Theorems.hex_5b.hex_57.Thm_Auto_aux_caseOneExactSlotTerms_M2
-- name    : Auto.aux_caseOneExactSlotTerms_M2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:41:13.684331+00:00
-- url     : https://prove2.me/theorems/5b57560b-d361-5634-9891-3635f69b8cc8
-- title:
--   Auto: aux case One Exact Slot Terms M2
-- statement:
--   The four non-padding slots of an orientation-zero occurrence are exactly the four
--   real-exponent products output by `aux_caseOne_threeBump_to_fourM2`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L3862-L3882
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L3862-L3882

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

theorem Auto.aux_caseOneExactSlotTerms_M2 (lam : ℤ → ℝ) (q : SequencePair × Fin 2)
    (j : ℤ) (w0 w1 : ℝ) (hu : q.2 = 0) :
    scaledBracketBumpReal (3 / 2 : ℝ) (Real.sqrt 2 * q.1 0 j) (w0 - w1) *
        scaledBracketBumpReal (3 / 2 : ℝ) (lam j) (w0 + w1) +
      scaledBracketBumpReal (3 / 2 : ℝ) (lam j) (w0 - w1) *
        scaledBracketBumpReal (3 / 2 : ℝ) (Real.sqrt 2 * q.1 1 j) (w0 + w1) +
      scaledBracketBumpReal (3 / 2 : ℝ) (lam j) (Real.sqrt 2 * w0) *
        scaledBracketBumpReal (3 / 2 : ℝ) (Real.sqrt 2 * q.1 0 j)
          (Real.sqrt 2 * w1) +
      scaledBracketBumpReal (3 / 2 : ℝ) (lam j) (Real.sqrt 2 * w0) *
        scaledBracketBumpReal (3 / 2 : ℝ) (Real.sqrt 2 * q.1 1 j)
          (Real.sqrt 2 * w1) =
      aux_caseOneExactSlotTerm lam q j (w0 - w1, w0 + w1) 1 +
        aux_caseOneExactSlotTerm lam q j (w0 - w1, w0 + w1) 2 +
        aux_caseOneExactSlotTerm lam q j (w0 - w1, w0 + w1) 3 +
        aux_caseOneExactSlotTerm lam q j (w0 - w1, w0 + w1) 4 := by sorry
