-- Prove2me | Theorems.hex_52.hex_cd.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_space_statement_of_lemmas
-- name    : Formalism.MainNotions.G.Joints.StandardMonomialSpace.space_statement_of_lemmas
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T08:24:47.358395+00:00
-- url     : https://prove2.me/theorems/52cd5bf6-e045-5ff8-9ea1-4f576180023a
-- title:
--   Standard Monomial Space: space statement of lemmas
-- statement:
--   The Standard Monomial Space construction uses the space statement of lemmas property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L2563-L2569
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L2563-L2569

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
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
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.StandardMonomialSpace
open Formalism.MainNotions.G
open Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.CovariantDegrees

theorem Formalism.MainNotions.G.Joints.StandardMonomialSpace.space_statement_of_lemmas (D : Formalism.BasicNotions.D7) (hA2 : HyperplaneRank D) (hA3 : DefiniteRankOne D) (hB1 : RotatedSumBound D) (hB3 : ConclusionB3 D) :
    Formalism.MainNotions.SelectionLemmas.NestedTypeBound D := by sorry
