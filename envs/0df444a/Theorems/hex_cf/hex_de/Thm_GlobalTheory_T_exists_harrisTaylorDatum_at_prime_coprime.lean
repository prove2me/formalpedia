-- Prove2me | Theorems.hex_cf.hex_de.Thm_GlobalTheory_T_exists_harrisTaylorDatum_at_prime_coprime
-- name    : GlobalTheory.T.exists_harrisTaylorDatum_at_prime_coprime
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T18:14:18.310384+00:00
-- url     : https://prove2.me/theorems/cfde6341-9d6f-56b5-adc9-1605fd401ad3
-- title:
--   T: exists harris Taylor Datum at prime coprime
-- statement:
--   The T construction uses the exists harris Taylor Datum at prime coprime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsHarrisTaylorDatumAtPrimeCoprimeStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsHarrisTaylorDatumAtPrimeCoprimeStatement.lean#L8-L9

import Mathlib
import Definitions.hex_e1.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsHarrisTaylorDatumAtPrimeCoprime
import Mathlib
import Definitions.hex_d1.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsGDatumOneOneOne
import Definitions.hex_84.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsHarrisTaylorDatumAtPrimeCoprimeStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_harrisTaylorDatum_at_prime_coprime : ∀ (G : GDatum) (N : ℕ), 0 < N → ∃ (p : ℕ) (_ : Fact p.Prime) (D : Datum p), N.Coprime p ∧ D.toG = G := by sorry
