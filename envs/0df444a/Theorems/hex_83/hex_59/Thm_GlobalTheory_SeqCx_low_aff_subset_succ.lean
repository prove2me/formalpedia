-- Prove2me | Theorems.hex_83.hex_59.Thm_GlobalTheory_SeqCx_low_aff_subset_succ
-- name    : GlobalTheory.SeqCx.low_aff_subset_succ
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T16:10:07.97526+00:00
-- url     : https://prove2.me/theorems/8359ae0e-ee78-5f93-a711-c44e2a3ed356
-- title:
--   Seq Cx: low aff subset succ
-- statement:
--   The Seq Cx construction uses the low aff subset succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/HomologicalStability/LinkExactnessStability/ExactAtLinkSuccUnionTranslateOfCoordOne.lean#L11-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/HomologicalStability/LinkExactnessStability/ExactAtLinkSuccUnionTranslateOfCoordOne.lean#L11-L15

import Mathlib
import Definitions.hex_3c.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LinkExactAff
import Definitions.hex_73.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_SeqComplexExactAtOfAllLinksExactAt
import Definitions.hex_76.hex_04.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_SubClosedAndPermAndLinearEquivInvariantUniM
import Definitions.hex_9f.hex_69.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_LinkInUniMEqShorterOfFormEqOne
import Definitions.hex_61.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_ExactAtLinkSuccUnionTranslateOfCoordOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SeqCx Matrix
open GlobalTheory GlobalTheory.SeqCx

theorem GlobalTheory.SeqCx.low_aff_subset_succ (R : Type) [CommRing R] (n j : ℕ) :
    low R n ∪ aff R n j ⊆ low R (n + 1) ∪ aff R (n + 1) j := by sorry
