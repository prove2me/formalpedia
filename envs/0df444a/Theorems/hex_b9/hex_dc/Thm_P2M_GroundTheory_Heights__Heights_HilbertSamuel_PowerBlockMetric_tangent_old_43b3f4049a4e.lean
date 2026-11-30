-- Prove2me | Theorems.hex_b9.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_tangent_old_43b3f4049a4e
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_tangent_old_43b3f4049a4e
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:40:18.084874+00:00
-- url     : https://prove2.me/theorems/b9dc032b-673d-5a11-b491-9ee9436bacd0
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Metric tangent old 43b3f4049a4e: P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Metric tangent old 43b3f4049a4e
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Metric tangent old 43b3f4049a4e construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Metric tangent old 43b3f4049a4e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockMetric.lean#L441-L457
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockMetric.lean#L441-L457

import Mathlib
import Definitions.hex_61.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionNormSqExtension
import Definitions.hex_88.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPowerBlockMetric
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open scoped Topology
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.PowerBlockMetric
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_tangent_old_43b3f4049a4e {y : (Σ k, ι k) → Ω} {N : ℕ} {v : Fin N → Ω} {P0 : Ideal (MRing ι)}
    (hP0 : P0 ≤ mCoordIdeal y) {z w : (Σ k, addIdx ι N k) → ℂ}
    (hw : IsConeTangent (Int.castRingHom ℂ) (mCoordIdeal (addBlock y v)) z w) :
    IsConeTangent (Int.castRingHom ℂ) P0 (basePart₂ z) (basePart₂ w) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«PowerBlockMetric».«tangent_old» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_tangent_old_43b3f4049a4e
