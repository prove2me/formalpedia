-- Prove2me | Theorems.hex_8b.hex_57.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionSupBound_ptNorm_smul_41178be12c99
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionSupBound_ptNorm_smul_41178be12c99
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:20:04.619478+00:00
-- url     : https://prove2.me/theorems/8b574c1f-04ef-50ae-b09a-22f6169ae1bd
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Sup Bound pt Norm smul 41178be12c99: P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Sup Bound pt Norm smul 41178be12c99
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Sup Bound pt Norm smul 41178be12c99 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Sup Bound pt Norm smul 41178be12c99 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PResolutionSupBound.lean#L27-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PResolutionSupBound.lean#L27-L32

import Mathlib
import Definitions.hex_c5.hex_ec.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResolutionImageSup
import Definitions.hex_a0.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNonvanishingDense
import Definitions.hex_30.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PResolutionSupBound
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MeasureTheory Filter Topology
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ResolutionSupBound

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionSupBound_ptNorm_smul_41178be12c99 {ι : Type*} (m : ConeMetric ℂ ι) {n : ℕ} {f : MvPolynomial ι ℂ} (hf : f.IsHomogeneous n)
    {c : ℂ} (hc : c ≠ 0) (z : ι → ℂ) :
    ptNorm m (RingHom.id ℂ) n f (c • z) = ptNorm m (RingHom.id ℂ) n f z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ResolutionSupBound».«ptNorm_smul» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionSupBound_ptNorm_smul_41178be12c99
