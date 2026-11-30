-- Prove2me | Theorems.hex_7b.hex_df.Thm_GlobalTheory_T_exists_conj_idempotent_mod_prime_pow
-- name    : GlobalTheory.T.exists_conj_idempotent_mod_prime_pow
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T23:04:26.298681+00:00
-- url     : https://prove2.me/theorems/7bdfd520-a1d9-5e12-af96-4dc20f516528
-- title:
--   T: exists conj idempotent mod prime pow
-- statement:
--   The T construction uses the exists conj idempotent mod prime pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsConjIdempotentModPrimePowStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsConjIdempotentModPrimePowStatement.lean#L9-L10

import Mathlib
import Definitions.hex_90.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConjIdempotentModPrimePow
import Mathlib
import Definitions.hex_87.hex_27.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsGPull
import Definitions.hex_26.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEtPlace
import Definitions.hex_a8.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConjIdempotentModPrimePowStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen GlobalTheory.UPel.HT.EtLev
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_conj_idempotent_mod_prime_pow : ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (r : ℕ), ∃ ε u v : 𝓞 D.F, ε + D.bar ε = 1 + (p : 𝓞 D.F) ^ r * u ∧ ε * D.bar ε = (p : 𝓞 D.F) ^ r * v := by sorry
