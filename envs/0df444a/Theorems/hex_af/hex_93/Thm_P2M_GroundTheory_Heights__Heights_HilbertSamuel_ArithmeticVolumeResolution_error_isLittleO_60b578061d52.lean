-- Prove2me | Theorems.hex_af.hex_93.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ArithmeticVolumeResolution_error_isLittleO_60b578061d52
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ArithmeticVolumeResolution_error_isLittleO_60b578061d52
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:17:30.966406+00:00
-- url     : https://prove2.me/theorems/af93040b-998f-52d8-9004-8aa06af29fc0
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Arithmetic Volume Resolution error is Little O 60b578061d52: P2 M Ground Theory Heights  Heights Hilbert Samuel Arithmetic Volume Resolution error is
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Arithmetic Volume Resolution error is Little O 60b578061d52 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Arithmetic Volume Resolution error is Little O 60b578061d52 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/AevalMulMemChartRingZ.lean#L66-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/AevalMulMemChartRingZ.lean#L66-L77

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_d6.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResVolume
import Definitions.hex_f6.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSupBoundCount
import Definitions.hex_3a.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSmallPacking
import Definitions.hex_df.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AevalMulMemChartRingZ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory Filter Asymptotics MeasureTheory
  Topology
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ArithmeticVolumeResolution
variable {ι0 : Type} [Fintype ι0]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ArithmeticVolumeResolution_error_isLittleO_60b578061d52 (D : ℕ) (K₁ K₂ : ℝ) :
    (fun n : ℕ => K₁ * (n : ℝ) ^ D + K₂ * ((n : ℝ) ^ D * Real.log n)) =o[atTop] pw D := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ArithmeticVolumeResolution».«error_isLittleO» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ArithmeticVolumeResolution_error_isLittleO_60b578061d52
