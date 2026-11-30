-- Prove2me | Theorems.hex_af.hex_7a.Thm_GlobalTheory_SgLoc_Top_localField_isCompact_integer
-- name    : GlobalTheory.SgLoc.Top.localField_isCompact_integer
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-24T20:09:42.103203+00:00
-- url     : https://prove2.me/theorems/af7aeda7-0381-40fc-b24c-be288a85131c
-- title:
--   Top: local Field is Compact integer
-- statement:
--   The Top construction uses the local Field is Compact integer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/T2SpaceOfIsNonarchimedeanLocalFieldFlagMeasures.lean#L41-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/T2SpaceOfIsNonarchimedeanLocalFieldFlagMeasures.lean#L41-L41

import Mathlib
import Definitions.hex_12.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FractionFieldToGenericStalkAlgebraMapEq
import Definitions.hex_af.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RowRawRange
import Definitions.hex_bd.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_T2SpaceOfIsNonarchimedeanLocalFieldFlagMeasures
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel MeasureTheory Formalism.MainNotions.S.Loc
open GlobalTheory GlobalTheory.SgLoc GlobalTheory.SgLoc.Top
variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.SgLoc.Top.localField_isCompact_integer : IsCompact (𝒪[F] : Set F) := by sorry
