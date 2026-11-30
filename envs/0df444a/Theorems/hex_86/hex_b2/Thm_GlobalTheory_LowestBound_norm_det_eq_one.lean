-- Prove2me | Theorems.hex_86.hex_b2.Thm_GlobalTheory_LowestBound_norm_det_eq_one
-- name    : GlobalTheory.LowestBound.norm_det_eq_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:48:28.436146+00:00
-- url     : https://prove2.me/theorems/86b28d8d-64af-4797-95f7-f66271051fdc
-- title:
--   Lowest Bound: norm det eq one
-- statement:
--   The Lowest Bound construction uses the norm det eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ExtendByZeroAntitoneOffBreak.lean#L92-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ExtendByZeroAntitoneOffBreak.lean#L92-L102

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_5d.hex_05.Def_Development_AbelianVarietyTheory_Definitions_UpperBounds_FreeBallIffOfDimXEqZero
import Definitions.hex_f8.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LowestWeightFunctionMulEq
import Definitions.hex_16.hex_74.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsOrthonormalOfLinearIndependent
import Definitions.hex_71.hex_59.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExtendByZeroAntitoneOffBreak
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open GlobalTheory GlobalTheory.LowestBound

theorem GlobalTheory.LowestBound.norm_det_eq_one {r p : ℕ} (Y : Matrix (Fin r) (Fin r) ℂ)
    (hY : Yᵀ * (Matrix.diagonal fun a : Fin r => ((sgn p (a : ℕ) : ℝ) : ℂ)) * Y.map (starRingEnd ℂ) =
      Matrix.diagonal fun a : Fin r => ((sgn p (a : ℕ) : ℝ) : ℂ)) : ‖Y.det‖ = 1 := by sorry
