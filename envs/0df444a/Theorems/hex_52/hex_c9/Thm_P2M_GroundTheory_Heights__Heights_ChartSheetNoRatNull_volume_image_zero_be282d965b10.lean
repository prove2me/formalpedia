-- Prove2me | Theorems.hex_52.hex_c9.Thm_P2M_GroundTheory_Heights__Heights_ChartSheetNoRatNull_volume_image_zero_be282d965b10
-- name    : P2M_GroundTheory_Heights__Heights_ChartSheetNoRatNull_volume_image_zero_be282d965b10
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:15:06.885558+00:00
-- url     : https://prove2.me/theorems/52c9d5c7-5c2c-527b-a252-8217a4e35500
-- title:
--   P2 M Ground Theory Heights  Heights Chart Sheet No Rat Null volume image zero be282d965b10: P2 M Ground Theory Heights  Heights Chart Sheet No Rat Null volume image zero be282d965b10
-- statement:
--   The P2 M Ground Theory Heights  Heights Chart Sheet No Rat Null volume image zero be282d965b10 construction uses the P2 M Ground Theory Heights  Heights Chart Sheet No Rat Null volume image zero be282d965b10 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PChartSheetNoRatNull.lean#L56-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PChartSheetNoRatNull.lean#L56-L62

import Mathlib
import Definitions.hex_70.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StChartSheetNoRatNull
import Definitions.hex_33.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PCriticalFibreInfinite
import Definitions.hex_14.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetOnlyNull
import Definitions.hex_fb.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PDiscriminantSheetCover
import Definitions.hex_f2.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PBadSetSmaller
import Definitions.hex_1e.hex_55.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_NullZero
import Definitions.hex_be.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PChartSheetNoRatNull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets
noncomputable section
open GroundTheory.Heights₂.Heights.ChartSheetNoRatNull
variable {n d : ℕ}

theorem P2M_GroundTheory_Heights__Heights_ChartSheetNoRatNull_volume_image_zero_be282d965b10 {J : Ideal (MvPolynomial (Fin n) ℂ)} {A : Matrix (Fin d) (Fin n) ℂ}
    {q : MvPolynomial (Fin n) ℂ} (hJ : J.IsPrime) (hA : IsFiniteProjection J A) (hq : q ∉ J) :
    volume ((fun x => A *ᵥ x) '' {x | x ∈ zeroSet J ∧ eval x q = 0}) = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChartSheetNoRatNull».«volume_image_zero» := P2M_GroundTheory_Heights__Heights_ChartSheetNoRatNull_volume_image_zero_be282d965b10
