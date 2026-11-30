-- Prove2me | Theorems.hex_90.hex_72.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullSectionIntegral_aeval_scale_eq_zero_f8305d3bdd22
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullSectionIntegral_aeval_scale_eq_zero_f8305d3bdd22
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:39:55.45413+00:00
-- url     : https://prove2.me/theorems/90720a7e-9b2d-527e-a683-dcbf52fa01ad
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Pull Section Integral aeval scale eq zero f8305d3bdd22: P2 M Ground Theory Heights  Heights Hilbert Samuel Pull Section Integral aeval scale eq zero
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Pull Section Integral aeval scale eq zero f8305d3bdd22 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Pull Section Integral aeval scale eq zero f8305d3bdd22 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPullSectionIntegral.lean#L42-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPullSectionIntegral.lean#L42-L44

import Mathlib
import Definitions.hex_50.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPullSectionIntegral
import Definitions.hex_fa.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPullSectionIntegral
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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.PullSectionIntegral
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullSectionIntegral_aeval_scale_eq_zero_f8305d3bdd22 {y : (Σ k, ι k) → Ω} (t : K → Ω) {f : MRing ι} (hf : f ∈ mCoordIdeal y) :
    aeval (fun p => t p.1 * y p) f = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«PullSectionIntegral».«aeval_scale_eq_zero» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullSectionIntegral_aeval_scale_eq_zero_f8305d3bdd22
