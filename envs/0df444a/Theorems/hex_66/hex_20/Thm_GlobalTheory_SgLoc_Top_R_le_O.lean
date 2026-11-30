-- Prove2me | Theorems.hex_66.hex_20.Thm_GlobalTheory_SgLoc_Top_R_le_O
-- name    : GlobalTheory.SgLoc.Top.R_le_O
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-24T20:09:49.606801+00:00
-- url     : https://prove2.me/theorems/66205978-834b-4f50-bbe4-40aadf8f8cee
-- title:
--   Top: R le O
-- statement:
--   The Top construction uses the R le O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/T2SpaceOfIsNonarchimedeanLocalFieldFlagMeasures.lean#L223-L247
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/T2SpaceOfIsNonarchimedeanLocalFieldFlagMeasures.lean#L223-L247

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
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E]
variable [MeasurableSpace E]

theorem GlobalTheory.SgLoc.Top.R_le_O (M : Model F E) : M.R ≤ M.L.O := by sorry
