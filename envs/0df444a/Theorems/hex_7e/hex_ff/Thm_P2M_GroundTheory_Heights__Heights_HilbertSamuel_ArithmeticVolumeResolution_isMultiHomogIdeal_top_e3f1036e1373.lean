-- Prove2me | Theorems.hex_7e.hex_ff.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ArithmeticVolumeResolution_isMultiHomogIdeal_top_e3f1036e1373
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ArithmeticVolumeResolution_isMultiHomogIdeal_top_e3f1036e1373
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:17:28.109579+00:00
-- url     : https://prove2.me/theorems/7effcac0-0647-5932-be15-7f61212c6209
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Arithmetic Volume Resolution is Multi Homog Ideal top e3f1036e1373: P2 M Ground Theory Heights  Heights Hilbert Samuel Arithmetic Volume Resolution i
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Arithmetic Volume Resolution is Multi Homog Ideal top e3f1036e1373 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Arithmetic Volume Resolution is Multi Homog Ideal top e3f1036e1373 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/AevalMulMemChartRingZ.lean#L33-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/AevalMulMemChartRingZ.lean#L33-L35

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ArithmeticVolumeResolution_isMultiHomogIdeal_top_e3f1036e1373 : IsMultiHomogIdeal (⊤ : Ideal (MRing (fun _ : Unit => ι0))) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ArithmeticVolumeResolution».«isMultiHomogIdeal_top» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ArithmeticVolumeResolution_isMultiHomogIdeal_top_e3f1036e1373
