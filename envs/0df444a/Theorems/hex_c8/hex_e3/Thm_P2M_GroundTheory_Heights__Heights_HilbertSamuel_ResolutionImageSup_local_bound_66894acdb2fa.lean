-- Prove2me | Theorems.hex_c8.hex_e3.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionImageSup_local_bound_66894acdb2fa
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionImageSup_local_bound_66894acdb2fa
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:24:46.538489+00:00
-- url     : https://prove2.me/theorems/c8e3a738-a82f-59b7-92b0-a3ebdcf4b8fa
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Image Sup local bound 66894acdb2fa: P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Image Sup local bound 66894acdb2fa
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Image Sup local bound 66894acdb2fa construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Image Sup local bound 66894acdb2fa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PResolutionImageSup.lean#L107-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PResolutionImageSup.lean#L107-L175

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionImageSup_local_bound_66894acdb2fa (hC : ChartSupBound.Statement) (d : HSMDatum D Ω κ) (x₀ : d.R.X) :
    ∃ N : Set d.R.X, IsOpen N ∧ x₀ ∈ N ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      ∀ f : MvPolynomial (Ix κ) ℂ, f.IsHomogeneous n → ∀ y ∈ N,
        ptNorm d.m (RingHom.id ℂ) n f (resPt d y) ^ 2 ≤ C * (n : ℝ) ^ D * resolutionVolumeL2Complex d n f ^ 2 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ResolutionImageSup».«local_bound» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionImageSup_local_bound_66894acdb2fa
