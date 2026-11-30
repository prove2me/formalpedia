-- Prove2me | Theorems.hex_51.hex_66.Thm_P2M_GlobalTheory_SeqCx_mapDomain_prepend_apply__73d9c140f418
-- name    : P2M_GlobalTheory_SeqCx_mapDomain_prepend_apply__73d9c140f418
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T15:43:08.681716+00:00
-- url     : https://prove2.me/theorems/516689a5-f67d-5d0c-bb9a-b51b1ac49a72
-- title:
--   P2 M Global Theory Seq Cx map Domain prepend apply  73d9c140f418: P2 M Global Theory Seq Cx map Domain prepend apply  73d9c140f418
-- statement:
--   The P2 M Global Theory Seq Cx map Domain prepend apply  73d9c140f418 construction uses the P2 M Global Theory Seq Cx map Domain prepend apply  73d9c140f418 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/HomologicalStability/LinkExactnessStability/SeqChainCycleRetractionOfLinkExact.lean#L12-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/HomologicalStability/LinkExactnessStability/SeqChainCycleRetractionOfLinkExact.lean#L12-L22

import Mathlib
import Definitions.hex_48.hex_97.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_SubClosed
import Definitions.hex_f4.hex_b3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_SeqChainBoundaryPrefixChain
import Definitions.hex_2a.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_SeqChainCycleRetractionOfLinkExact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SeqCx Matrix
open Classical
noncomputable section
open GlobalTheory GlobalTheory.SeqCx

theorem P2M_GlobalTheory_SeqCx_mapDomain_prepend_apply__73d9c140f418 {V : Type} (τ : List V) (y : List V →₀ ℤ) (l : List V) :
    Finsupp.mapDomain (fun w => τ ++ w) y l = if τ <+: l then y (l.drop τ.length) else 0 := by sorry

alias «GlobalTheory».«SeqCx».«mapDomain_prepend_apply'» := P2M_GlobalTheory_SeqCx_mapDomain_prepend_apply__73d9c140f418
