-- Prove2me | Theorems.hex_da.hex_62.Thm_GlobalTheory_LthPowRed_finiteDimensional_adjoin_map
-- name    : GlobalTheory.LthPowRed.finiteDimensional_adjoin_map
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:38:26.600724+00:00
-- url     : https://prove2.me/theorems/da627983-254e-432b-90f8-90a711c155d5
-- title:
--   Lth Pow Red: finite Dimensional adjoin map
-- statement:
--   The Lth Pow Red construction uses the finite Dimensional adjoin map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NonLthPowerReductionAlmostAllPrimes.lean#L107-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NonLthPowerReductionAlmostAllPrimes.lean#L107-L128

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

theorem GlobalTheory.LthPowRed.finiteDimensional_adjoin_map {F K L : Type} [Field F] [Field K] [Field L] [Algebra F K]
    [Algebra K L] [Algebra F L] [IsScalarTower F K L] (hKL : FiniteDimensional K L) (t : K)
    (ht : FiniteDimensional (IntermediateField.adjoin F {t}) K) :
    FiniteDimensional (IntermediateField.adjoin F {algebraMap K L t}) L := by sorry
