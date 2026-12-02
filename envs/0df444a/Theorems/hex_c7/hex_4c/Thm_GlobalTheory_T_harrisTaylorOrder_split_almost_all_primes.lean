-- Prove2me | Theorems.hex_c7.hex_4c.Thm_GlobalTheory_T_harrisTaylorOrder_split_almost_all_primes
-- name    : GlobalTheory.T.harrisTaylorOrder_split_almost_all_primes
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T09:43:48.330429+00:00
-- url     : https://prove2.me/theorems/c74c4944-80fd-579a-9dc5-0d0360074a57
-- title:
--   T: harris Taylor Order split almost all primes
-- statement:
--   The T construction uses the harris Taylor Order split almost all primes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HarrisTaylorOrderSplitAlmostAllPrimesStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HarrisTaylorOrderSplitAlmostAllPrimesStatement.lean#L9-L10

import Mathlib
import Definitions.hex_e1.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HarrisTaylorOrderSplitAlmostAllPrimes
import Mathlib
import Definitions.hex_d1.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsGDatumOneOneOne
import Definitions.hex_53.hex_95.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HarrisTaylorOrderSplitAlmostAllPrimesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory.UPel.HT.Gen
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.harrisTaylorOrder_split_almost_all_primes : ∀ (G : GDatum), ∃ M : ℕ, 0 < M ∧ ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ M → Nonempty ((G.O ⊗[ℤ] ℤ_[p]) ≃ₐ[𝓞 G.F] Matrix (Fin G.m) (Fin G.m) (𝓞 G.F ⊗[ℤ] ℤ_[p])) := by sorry
