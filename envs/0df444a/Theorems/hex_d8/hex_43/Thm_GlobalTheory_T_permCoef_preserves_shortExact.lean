-- Prove2me | Theorems.hex_d8.hex_43.Thm_GlobalTheory_T_permCoef_preserves_shortExact
-- name    : GlobalTheory.T.permCoef_preserves_shortExact
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T15:30:44.234272+00:00
-- url     : https://prove2.me/theorems/d843fdff-24fc-5c6d-ae24-83569de1c92e
-- title:
--   T: perm Coef preserves short Exact
-- statement:
--   The T construction uses the perm Coef preserves short Exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/HomologicalStability/LinkExactnessStability/PermCoefPreservesShortExact.lean#L39-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/HomologicalStability/LinkExactnessStability/PermCoefPreservesShortExact.lean#L39-L41

import Mathlib
import Definitions.hex_d9.hex_bb.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PermRepSingle
import Definitions.hex_65.hex_8a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_PermCoefPreservesShortExact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits GlobalTheory.HomStab
open CategoryTheory CategoryTheory.Limits GlobalTheory.HomStab

theorem GlobalTheory.T.permCoef_preserves_shortExact : ∀ (k G : Type) [CommRing k] [Group G] (X : Type) [MulAction G X] (S : ShortComplex (Rep k G)), S.ShortExact → ∃ h : permCoef X S.f ≫ permCoef X S.g = 0, (ShortComplex.mk (permCoef X S.f) (permCoef X S.g) h).ShortExact := by sorry
