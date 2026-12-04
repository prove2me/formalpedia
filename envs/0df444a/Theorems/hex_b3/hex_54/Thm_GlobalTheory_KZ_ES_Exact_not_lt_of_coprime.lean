-- Prove2me | Theorems.hex_b3.hex_54.Thm_GlobalTheory_KZ_ES_Exact_not_lt_of_coprime
-- name    : GlobalTheory.KZ.ES.Exact.not_lt_of_coprime
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T15:59:05.84204+00:00
-- url     : https://prove2.me/theorems/b354e09a-01c6-5708-b1a2-3000a3314b55
-- title:
--   Exact: not lt of coprime
-- statement:
--   The Exact construction uses the not lt of coprime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsPowOfGaussValuationCongrOneAlmostAllPrimes.lean#L101-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsPowOfGaussValuationCongrOneAlmostAllPrimes.lean#L101-L112

import Mathlib
import Definitions.hex_a3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiagMod
import Definitions.hex_f3.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularFunctionTowerIntegrality
import Definitions.hex_f7.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationSubringGaloisStableOfKummerStatement
import Definitions.hex_93.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RootFFiniteGaloisIsPGroupStatement
import Definitions.hex_43.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaussValuationUniqueOnLthRootLevelFieldsStatement
import Definitions.hex_65.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemModularUnitsOfRootMemKummerAdjoinStatement
import Definitions.hex_51.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsPowOfGaussValuationCongrOneAlmostAllPrimes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ GlobalTheory.KZ.ES
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.ES GlobalTheory.KZ.ES.Exact

theorem GlobalTheory.KZ.ES.Exact.not_lt_of_coprime {L : Type} [Field L] (W : ValuationSubring L) {q m : ℕ} (h : Nat.Coprime m q)
    (hq : W.valuation (q : L) < 1) : ¬ W.valuation (m : L) < 1 := by sorry
