-- Prove2me | Theorems.hex_50.hex_ba.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionImageSup_continuous_ptNorm_resPt_00d285da2198
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionImageSup_continuous_ptNorm_resPt_00d285da2198
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:26:15.282287+00:00
-- url     : https://prove2.me/theorems/50ba56e8-6f5b-4ffc-8dec-2aba6e5d682e
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Image Sup continuous pt Norm res Pt 00d285da2198: P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Image Sup continuous pt No
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Image Sup continuous pt Norm res Pt 00d285da2198 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Image Sup continuous pt Norm res Pt 00d285da2198 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PResolutionImageSup.lean#L46-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PResolutionImageSup.lean#L46-L70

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
variable {D : ℕ} {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionImageSup_continuous_ptNorm_resPt_00d285da2198 (d : HSMDatum D Ω κ) {n : ℕ} {f : MvPolynomial (Ix κ) ℂ}
    (hf : f.IsHomogeneous n) : Continuous fun y => ptNorm d.m (RingHom.id ℂ) n f (resPt d y) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ResolutionImageSup».«continuous_ptNorm_resPt» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionImageSup_continuous_ptNorm_resPt_00d285da2198
