-- Prove2me | Theorems.hex_52.hex_81.Thm_GlobalTheory_PolarCompare_sq_compare_right
-- name    : GlobalTheory.PolarCompare.sq_compare_right
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:31:21.061131+00:00
-- url     : https://prove2.me/theorems/52812745-ecfd-4b81-9672-cb0215dd2c42
-- title:
--   Polar Compare: sq compare right
-- statement:
--   The Polar Compare construction uses the sq compare right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/PolarSqCompare.lean#L43-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/PolarSqCompare.lean#L43-L70

import Mathlib
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_59.hex_9e.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_PerpendicularEmbedding
import Definitions.hex_29.hex_33.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ContinuousMatrixEntryAbsSum
import Definitions.hex_6d.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CdScaleIsTrueScale
import Definitions.hex_26.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GaugeUnfold
import Definitions.hex_b9.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ContinuousGaussSp
import Definitions.hex_d7.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_QuadricPointGaugePolarCoordinatesCompareTangentG
import Definitions.hex_d5.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PolarSqCompare
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.PerpendicularEmbedding GlobalTheory.CompactDualQuot GlobalTheory.GaugeQuot GlobalTheory.Mem.Vol.Scale
open scoped ENNReal NNReal
open GlobalTheory GlobalTheory.PolarCompare

theorem GlobalTheory.PolarCompare.sq_compare_right {T S N E r s : ℝ} (hT : 0 ≤ T) (hS : 0 ≤ S) (hN : 0 ≤ N)
    (hr0 : 0 < r) (hr1 : r < 1 / 2) (hr : 11 * r < s - 1) (h1 : E ≤ N + S) (h2 : T ≤ 2 * E)
    (h3 : T ≤ 2 → T - T ^ 3 / 16 ≤ E)
    (h : N ^ 2 + 2 * S < r ^ 2) : T ^ 2 + 2 * S < s * r ^ 2 := by sorry
