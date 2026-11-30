-- Prove2me | Theorems.hex_66.hex_ce.Thm_PositivityTheory_HtPt_Famproj_exists_diff_gen
-- name    : PositivityTheory.HtPt.Famproj.exists_diff_gen
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:44:22.207222+00:00
-- url     : https://prove2.me/theorems/66ceb275-7f11-5c43-b893-2a1d5f14c9e1
-- title:
--   Famproj: exists diff gen
-- statement:
--   The Famproj construction uses the exists diff gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/FamprojAlg.lean#L141-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/FamprojAlg.lean#L141-L194

import Mathlib
import Definitions.hex_09.hex_d5.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LeadMinor
import Definitions.hex_ba.hex_e4.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FamprojAlg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Famproj
open NumberField GlobalTheory.CompanionTheory.Ar.HT

theorem PositivityTheory.HtPt.Famproj.exists_diff_gen (E : Type) [Field E] [NumberField E] (p : ℕ) [hp : Fact p.Prime] :
    ∃ δ ∈ differentIdeal ℤ (𝓞 E), ∃ r : ℤ, ¬ (p : ℤ) ∣ r ∧ ∀ x ∈ differentIdeal ℤ (𝓞 E), ∃ z, (r : 𝓞 E) * x = z * δ := by sorry
