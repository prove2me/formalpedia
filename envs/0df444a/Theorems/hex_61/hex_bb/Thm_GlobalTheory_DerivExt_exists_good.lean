-- Prove2me | Theorems.hex_61.hex_bb.Thm_GlobalTheory_DerivExt_exists_good
-- name    : GlobalTheory.DerivExt.exists_good
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:53:29.031736+00:00
-- url     : https://prove2.me/theorems/61bbe0e9-a2a3-5520-9896-7d07a45f5ea3
-- title:
--   Deriv Ext: exists good
-- statement:
--   The Deriv Ext construction uses the exists good property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/NadelVanishingPairs/NadelVanishingLemmas/ExistsDerivationNonPthPower.lean#L152-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/NadelVanishingPairs/NadelVanishingLemmas/ExistsDerivationNonPthPower.lean#L152-L163

import Mathlib
import Definitions.hex_a1.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEulerContraction
import Definitions.hex_80.hex_b1.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NadelVanishingPairs_NadelVanishingLemmas_ExistsDerivationNonPthPower
import Theorems.hex_13.hex_5a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_good

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.LogDR
open GlobalTheory GlobalTheory.DerivExt
open TrivSqZeroExt
variable {K : Type} [Field K]

theorem GlobalTheory.DerivExt.exists_good (p : ℕ) [Fact p.Prime] [CharP K p] (f : K) (hf : ∀ g : K, f ≠ g ^ p) :
    ∃ R, Good p f R := by sorry
