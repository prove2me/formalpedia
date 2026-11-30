-- Prove2me | Theorems.hex_cb.hex_2c.Thm_Auto_aux_caseOne_threeBump_to_exactSlots
-- name    : Auto.aux_caseOne_threeBump_to_exactSlots
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:42:07.559951+00:00
-- url     : https://prove2.me/theorems/cb2c6691-14a9-5f5c-887a-973f754704a8
-- title:
--   Auto: aux case One three Bump to exact Slots
-- statement:
--   The orientation-zero three-bump contribution is bounded by the same five-slot
--   occurrence package used for the final thirty-slot witness.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L3888-L3984
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L3888-L3984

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

theorem Auto.aux_caseOne_threeBump_to_exactSlots (lam : ℤ → ℝ)
    (hlam : SpacedSequence lam) (q : SequencePair × Fin 2)
    (hq : ∀ s : Fin 2, SpacedSequence (q.1 s)) (j : ℤ) (w0 w1 : ℝ)
    (hu : q.2 = 0) (ht0lam : q.1 0 j ≤ lam j) (ht1lam : q.1 1 j ≤ lam j) :
    (∫ p : ℝ, scaledBracketBumpReal 2 (lam j) (w0 + p) *
      scaledBracketBumpReal (3 / 2 : ℝ) (q.1 0 j) (-w1 - p) *
      scaledBracketBumpReal (3 / 2 : ℝ) (q.1 1 j) (w1 - p)) ≤
      16 * C_bumpTriangle (-(1 / 2 : ℝ)) (1 / 2) (3 / 2) (3 / 2) *
        C_twoBumpEstimate (3 / 2) (3 / 2) *
          ∑ r : Fin 5,
            aux_caseOneExactSlotTerm lam q j (w0 - w1, w0 + w1) r := by sorry
