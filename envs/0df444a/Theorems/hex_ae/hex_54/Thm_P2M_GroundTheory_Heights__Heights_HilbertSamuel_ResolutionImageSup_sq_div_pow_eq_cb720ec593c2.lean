-- Prove2me | Theorems.hex_ae.hex_54.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionImageSup_sq_div_pow_eq_cb720ec593c2
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionImageSup_sq_div_pow_eq_cb720ec593c2
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:24:54.797678+00:00
-- url     : https://prove2.me/theorems/ae5417a2-cdff-5f94-aef2-96c854cdc6e2
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Image Sup sq div pow eq cb720ec593c2: P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Image Sup sq div pow eq cb720ec593c2
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Image Sup sq div pow eq cb720ec593c2 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Image Sup sq div pow eq cb720ec593c2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PResolutionImageSup.lean#L23-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PResolutionImageSup.lean#L23-L28

import Mathlib
import Definitions.hex_c5.hex_ec.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResolutionImageSup
import Definitions.hex_e4.hex_f0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsChartSup
import Definitions.hex_30.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PResolutionSupBound
import Definitions.hex_65.hex_71.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PResolutionImageSup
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.ResolutionImageSup

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionImageSup_sq_div_pow_eq_cb720ec593c2 {a r : ℝ} (hr : 0 < r) (n : ℕ) :
    (a / r ^ n) ^ 2 = a ^ 2 * Real.exp (-(n : ℝ) * (2 * Real.log r)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ResolutionImageSup».«sq_div_pow_eq» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionImageSup_sq_div_pow_eq_cb720ec593c2
