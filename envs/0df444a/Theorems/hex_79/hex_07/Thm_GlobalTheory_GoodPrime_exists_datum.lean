-- Prove2me | Theorems.hex_79.hex_07.Thm_GlobalTheory_GoodPrime_exists_datum
-- name    : GlobalTheory.GoodPrime.exists_datum
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T17:28:04.677208+00:00
-- url     : https://prove2.me/theorems/79079e4c-a893-435b-bed6-240289bd0da5
-- title:
--   Good Prime: exists datum
-- statement:
--   The Good Prime construction uses the exists datum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsHarrisTaylorDatumAtPrimeCoprime.lean#L55-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsHarrisTaylorDatumAtPrimeCoprime.lean#L55-L78

import Mathlib
import Definitions.hex_d1.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsGDatumOneOneOne
import Definitions.hex_95.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BilinFormInjectiveExistsNsmulMemRangeStatement
import Definitions.hex_53.hex_95.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HarrisTaylorOrderSplitAlmostAllPrimesStatement
import Definitions.hex_e1.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsHarrisTaylorDatumAtPrimeCoprime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen
open scoped TensorProduct
open GlobalTheory GlobalTheory.GoodPrime

theorem GlobalTheory.GoodPrime.exists_datum (G : GDatum) (N : ℕ) (hN : 0 < N) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (D : Datum p), N.Coprime p ∧ D.toG = G := by sorry
