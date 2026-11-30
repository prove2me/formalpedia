-- Prove2me | Theorems.hex_b0.hex_1a.Thm_P2M_GlobalTheory_LetterMap_ringMap_arc__9bf17ad7d379
-- name    : P2M_GlobalTheory_LetterMap_ringMap_arc__9bf17ad7d379
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:20:25.839267+00:00
-- url     : https://prove2.me/theorems/b01ac154-8776-52f1-8dc4-697f910b0770
-- title:
--   P2 M Global Theory Letter Map ring Map arc  9bf17ad7d379: P2 M Global Theory Letter Map ring Map arc  9bf17ad7d379
-- statement:
--   The P2 M Global Theory Letter Map ring Map arc  9bf17ad7d379 construction uses the P2 M Global Theory Letter Map ring Map arc  9bf17ad7d379 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsLetterRingBaseChange.lean#L89-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsLetterRingBaseChange.lean#L89-L94

import Mathlib
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_61.hex_87.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsLetterRingBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
noncomputable section
open GlobalTheory GlobalTheory.LetterMap
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}

theorem P2M_GlobalTheory_LetterMap_ringMap_arc__9bf17ad7d379 (Dw : Datum H) {K L : Type} [Field K] [Field L] (f : K →+* L) (g : PowerSeries K) :
    ringMap Dw f (arcι Dw K g) = arcι Dw L (PowerSeries.map f g) := by sorry

alias «GlobalTheory».«LetterMap».«ringMap_arcι» := P2M_GlobalTheory_LetterMap_ringMap_arc__9bf17ad7d379
