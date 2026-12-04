-- Prove2me | Theorems.hex_4c.hex_3d.Thm_Formalism_MainNotions_S_Inh_tie_termLoc_of_noTerms
-- name    : Formalism.MainNotions.S.Inh.tie_termLoc_of_noTerms
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T09:44:19.971439+00:00
-- url     : https://prove2.me/theorems/4c3d115d-1b99-529b-b3ef-7cbe6d447792
-- title:
--   Inh: tie term Loc of no Terms
-- statement:
--   The Inh construction uses the tie term Loc of no Terms property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TermTiesEmptyOfLargeIndex.lean#L498-L546
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TermTiesEmptyOfLargeIndex.lean#L498-L546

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
open Formalism.MainNotions.S.LocalSplitGroups
variable (D : D7) (p : PlF D)

theorem Formalism.MainNotions.S.Inh.tie_termLoc_of_noTerms (Y : TermTie D) (δ : ∀ p : PlF D, (D.s.atP p).Fp)
    (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep) (hcj : ∀ p, (M p).L.cj = (D.s.atP p).cj)
    (u u' : D.what₂.Word) (h : IsEmpty (D.s.Term u u')) (hR : tie_HRowsPos D u) : Nonempty (TermLoc D Y δ M u u') := by sorry
