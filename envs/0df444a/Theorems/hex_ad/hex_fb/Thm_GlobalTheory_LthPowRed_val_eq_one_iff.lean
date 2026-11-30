-- Prove2me | Theorems.hex_ad.hex_fb.Thm_GlobalTheory_LthPowRed_val_eq_one_iff
-- name    : GlobalTheory.LthPowRed.val_eq_one_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:45:05.068335+00:00
-- url     : https://prove2.me/theorems/adfbabb9-9109-56b7-8f0b-291ce3485732
-- title:
--   Lth Pow Red: val eq one iff
-- statement:
--   The Lth Pow Red construction uses the val eq one iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NonLthPowerReductionAlmostAllPrimes.lean#L46-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NonLthPowerReductionAlmostAllPrimes.lean#L46-L51

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_58.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaussValuationExtensionUniqueBertiniNoetherStatement
import Definitions.hex_05.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonLthPowerReductionAlmostAllPrimes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
noncomputable section
open GlobalTheory GlobalTheory.LthPowRed
open Polynomial

theorem GlobalTheory.LthPowRed.val_eq_one_iff {L : Type} [Field L] (A : ValuationSubring L) (x : L) :
    A.valuation x = 1 ↔ x ∈ A ∧ x ∉ A.nonunits := by sorry
