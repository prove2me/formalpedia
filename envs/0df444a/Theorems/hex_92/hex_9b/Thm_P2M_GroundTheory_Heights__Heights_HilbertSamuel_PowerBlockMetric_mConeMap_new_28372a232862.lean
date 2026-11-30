-- Prove2me | Theorems.hex_92.hex_9b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_mConeMap_new_28372a232862
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_mConeMap_new_28372a232862
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:39:31.443649+00:00
-- url     : https://prove2.me/theorems/929bf6d9-d8f1-58fb-b4e9-59356e18b89f
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Metric m Cone Map new 28372a232862: P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Metric m Cone Map new 28372a232862
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Metric m Cone Map new 28372a232862 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Metric m Cone Map new 28372a232862 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockMetric.lean#L375-L377
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockMetric.lean#L375-L377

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_mConeMap_new_28372a232862 (y : (Σ k, ι k) → Ω) {N : ℕ} (v : Fin N → Ω) (j : Fin N) :
    mConeMap (addBlock y v) (X ⟨none, j⟩ : MRing (addIdx ι N)) = MvPolynomial.C (v j) * MvPolynomial.X none := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«PowerBlockMetric».«mConeMap_new» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_mConeMap_new_28372a232862
