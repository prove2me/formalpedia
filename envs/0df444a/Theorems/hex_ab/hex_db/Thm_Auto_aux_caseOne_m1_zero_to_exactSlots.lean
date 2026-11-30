-- Prove2me | Theorems.hex_ab.hex_db.Thm_Auto_aux_caseOne_m1_zero_to_exactSlots
-- name    : Auto.aux_caseOne_m1_zero_to_exactSlots
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:43:39.617541+00:00
-- url     : https://prove2.me/theorems/abdba467-a8cd-5025-9c0b-473af7a96e6e
-- title:
--   Auto: aux case One m1 zero to exact Slots
-- statement:
--   The orientation-zero M₁ contribution is absorbed by the same five exact slots as
--   the M₂ contribution.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L4056-L4104
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L4056-L4104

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

theorem Auto.aux_caseOne_m1_zero_to_exactSlots (lam : ℤ → ℝ)
    (hlam : SpacedSequence lam) (q : SequencePair × Fin 2)
    (hq : ∀ s : Fin 2, SpacedSequence (q.1 s)) (j : ℤ) (w0 w1 : ℝ)
    (hu : q.2 = 0) :
    scaledBracketBumpReal 2 (lam j) w0 *
        (∫ p : ℝ, scaledBracketBumpReal (3 / 2 : ℝ) (q.1 0 j) (-w1 - p) *
          scaledBracketBumpReal (3 / 2 : ℝ) (q.1 1 j) (w1 - p)) ≤
      C_twoBumpEstimate (3 / 2) (3 / 2) *
        ∑ r : Fin 5,
          aux_caseOneExactSlotTerm lam q j (w0 - w1, w0 + w1) r := by sorry
