-- Prove2me | Theorems.hex_5a.hex_15.Thm_GlobalTheory_T_fractionRing_away_etale_dedekind_artinian_reduced
-- name    : GlobalTheory.T.fractionRing_away_etale_dedekind_artinian_reduced
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:26:55.547444+00:00
-- url     : https://prove2.me/theorems/5a1505d8-3e0d-5dad-ae67-a1422db85a85
-- title:
--   T: fraction Ring away etale dedekind artinian reduced
-- statement:
--   The T construction uses the fraction Ring away etale dedekind artinian reduced property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FractionRingAwayEtaleDedekindArtinianReducedStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FractionRingAwayEtaleDedekindArtinianReducedStatement.lean#L5-L6

import Mathlib
import Definitions.hex_f1.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FractionRingAwayEtaleDedekindArtinianReduced
import Mathlib
import Definitions.hex_80.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FractionRingAwayEtaleDedekindArtinianReducedStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.fractionRing_away_etale_dedekind_artinian_reduced : ∀ (B : Type) [CommRing B] [IsDedekindDomain B] (f : B) (A' : Type) [CommRing A'] [Algebra B A'] [Algebra.Etale B A'], IsArtinianRing (FractionRing (Localization.Away (algebraMap B A' f))) ∧ IsReduced (FractionRing (Localization.Away (algebraMap B A' f))) := by sorry
