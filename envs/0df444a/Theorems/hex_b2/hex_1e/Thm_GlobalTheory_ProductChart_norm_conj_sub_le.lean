-- Prove2me | Theorems.hex_b2.hex_1e.Thm_GlobalTheory_ProductChart_norm_conj_sub_le
-- name    : GlobalTheory.ProductChart.norm_conj_sub_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:19:00.385388+00:00
-- url     : https://prove2.me/theorems/b21e6d3d-e019-50c8-b666-3c90fdd268fe
-- title:
--   Product Chart: norm conj sub le
-- statement:
--   The Product Chart construction uses the norm conj sub le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/EventuallyBallSubset.lean#L95-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/EventuallyBallSubset.lean#L95-L106

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_8a.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormExpSubOneLeExpNorm
import Definitions.hex_b8.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrderedProductExpExpandingRealSmul
import Definitions.hex_17.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EventuallyBallSubset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField MeasureTheory Finset
open scoped InnerProductSpace
open GlobalTheory
open GlobalTheory.ProductChart
variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
omit [NormedAlgebra ℝ A] [CompleteSpace A]

theorem GlobalTheory.ProductChart.norm_conj_sub_le {x y e : A} {a : ℝ} (hx : ‖x - 1‖ ≤ a - 1) (hy : ‖y - 1‖ ≤ a - 1)
    (he : ‖e‖ ≤ 1) : ‖x * e * y - e‖ ≤ a * a - 1 := by sorry
