-- Prove2me | Theorems.hex_75.hex_7f.Thm_Formalism_MainNotions_S_Inh_tie_idTerm_ok
-- name    : Formalism.MainNotions.S.Inh.tie_idTerm_ok
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T09:58:58.104603+00:00
-- url     : https://prove2.me/theorems/757faca5-d865-5535-93a5-331b3cd6905f
-- title:
--   Inh: tie id Term ok
-- statement:
--   The Inh construction uses the tie id Term ok property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TermTiesEmptyOfLargeIndex.lean#L194-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TermTiesEmptyOfLargeIndex.lean#L194-L200

import Definitions.hex_de.hex_6a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FlagEEqHyperbolic
import Definitions.hex_e9.hex_45.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalGroupInFamilyNontrivial
import Definitions.hex_9e.hex_a8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UniformConstantsAndStatements
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_f2.hex_00.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleClassGroupCardPos
import Definitions.hex_91.hex_03.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TermTiesEmptyOfLargeIndex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Inh
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.MainNotions.S.Inh.tie_idTerm_ok (D : D7) (Λ : Submodule (𝓞 D.host.E) (hS D).V) {T : D.host.E}
    (F : LFlag (hS D) D.R.rS T) (h : FixedHyp D Λ F) :
    IsLift Λ F ∧ IsAdmissible Λ (gS D) F F ∧ IsFixedConv Λ (gS D) F ∧
      IsPair Λ F F F (LinearEquiv.refl _ _) (gS D) := by sorry
