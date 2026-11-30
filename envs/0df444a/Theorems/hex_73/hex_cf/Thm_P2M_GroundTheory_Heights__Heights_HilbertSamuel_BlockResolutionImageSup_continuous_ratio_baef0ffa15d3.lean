-- Prove2me | Theorems.hex_73.hex_cf.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockResolutionImageSup_continuous_ratio_baef0ffa15d3
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockResolutionImageSup_continuous_ratio_baef0ffa15d3
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:17:47.30116+00:00
-- url     : https://prove2.me/theorems/73cf5e8e-feab-5b66-ad58-17cedefb0031
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Block Resolution Image Sup continuous ratio baef0ffa15d3: P2 M Ground Theory Heights  Heights Hilbert Samuel Block Resolution Image Sup continuous ra
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Block Resolution Image Sup continuous ratio baef0ffa15d3 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Block Resolution Image Sup continuous ratio baef0ffa15d3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockResolutionImageSup.lean#L110-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockResolutionImageSup.lean#L110-L133

import Mathlib
import Definitions.hex_bd.hex_f4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockResolutionImageSup
import Definitions.hex_e4.hex_f0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsChartSup
import Definitions.hex_1c.hex_b7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockResolutionImageSup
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm.M MeasureTheory Set Filter Topology
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.BlockResolutionImageSup
variable {D : ℕ} {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {Ω : Type} [Field Ω] [CharZero Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockResolutionImageSup_continuous_ratio_baef0ffa15d3 (d : HSMBlockDatum D K ι Ω) {n : ℕ} {f : MRingOver ℂ ι}
    (hf : IsMultiHomog f (blockDeg d.k₀ n)) :
    Continuous fun y => ‖eval (blockPt d y) f‖ / d.A.h (blockPt d y) ^ n := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BlockResolutionImageSup».«continuous_ratio» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockResolutionImageSup_continuous_ratio_baef0ffa15d3
