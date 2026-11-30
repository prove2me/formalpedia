-- Prove2me | Theorems.hex_95.hex_8e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockResolutionImageSup_sq_div_pow_eq_5b68c7b8513c
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockResolutionImageSup_sq_div_pow_eq_5b68c7b8513c
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:17:43.635237+00:00
-- url     : https://prove2.me/theorems/958e5a60-01dd-57b8-9072-01da57addcf4
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Block Resolution Image Sup sq div pow eq 5b68c7b8513c: P2 M Ground Theory Heights  Heights Hilbert Samuel Block Resolution Image Sup sq div pow eq 5b
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Block Resolution Image Sup sq div pow eq 5b68c7b8513c construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Block Resolution Image Sup sq div pow eq 5b68c7b8513c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockResolutionImageSup.lean#L22-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockResolutionImageSup.lean#L22-L27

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockResolutionImageSup_sq_div_pow_eq_5b68c7b8513c {a r : ℝ} (hr : 0 < r) (n : ℕ) :
    (a / r ^ n) ^ 2 = a ^ 2 * Real.exp (-(n : ℝ) * (2 * Real.log r)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BlockResolutionImageSup».«sq_div_pow_eq» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockResolutionImageSup_sq_div_pow_eq_5b68c7b8513c
