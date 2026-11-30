-- Prove2me | Theorems.hex_d5.hex_59.Thm_Formalism_MainNotions_SelectionLemmas_Pf_second_estimate_of_rank_bound
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.second_estimate_of_rank_bound
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:46:22.511995+00:00
-- url     : https://prove2.me/theorems/d5590ca3-ab84-5072-8b20-b7b2a6b48f94
-- title:
--   Pf: second estimate of rank bound
-- statement:
--   The Pf construction uses the second estimate of rank bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/NonemptyDvrSettingOfStandard.lean#L136-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/NonemptyDvrSettingOfStandard.lean#L136-L166

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Definitions.hex_c5.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_NonemptyDvrSettingOfStandard
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas

theorem Formalism.MainNotions.SelectionLemmas.Pf.second_estimate_of_rank_bound (D : Formalism.BasicNotions.D7) (C₀ Crk : ℝ) (hC₀ : 0 < C₀) (hCrk : 0 < Crk)
    (hDeg : RestDeg) (hSel : RestSel) (hRank : AdmB D → RestRank C₀ Crk) : SecondPartClosed D := by sorry
