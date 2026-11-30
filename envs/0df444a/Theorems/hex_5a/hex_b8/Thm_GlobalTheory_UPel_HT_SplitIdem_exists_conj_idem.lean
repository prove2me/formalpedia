-- Prove2me | Theorems.hex_5a.hex_b8.Thm_GlobalTheory_UPel_HT_SplitIdem_exists_conj_idem
-- name    : GlobalTheory.UPel.HT.SplitIdem.exists_conj_idem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T23:04:29.083246+00:00
-- url     : https://prove2.me/theorems/5ab8db4b-8d43-42b7-8718-361c23895b87
-- title:
--   Split Idem: exists conj idem
-- statement:
--   The Split Idem construction uses the exists conj idem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsConjIdempotentModPrimePow.lean#L33-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsConjIdempotentModPrimePow.lean#L33-L49

import Mathlib
import Definitions.hex_87.hex_27.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsGPull
import Definitions.hex_26.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEtPlace
import Definitions.hex_90.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConjIdempotentModPrimePow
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
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.SplitIdem

theorem GlobalTheory.UPel.HT.SplitIdem.exists_conj_idem : ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (r : ℕ), ∃ ε u v : 𝓞 D.F,
    ε + D.bar ε = 1 + (p : 𝓞 D.F) ^ r * u ∧ ε * D.bar ε = (p : 𝓞 D.F) ^ r * v := by sorry
