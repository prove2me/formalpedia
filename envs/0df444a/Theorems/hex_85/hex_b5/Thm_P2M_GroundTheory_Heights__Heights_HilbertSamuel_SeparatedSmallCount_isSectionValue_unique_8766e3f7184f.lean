-- Prove2me | Theorems.hex_85.hex_b5.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SeparatedSmallCount_isSectionValue_unique_8766e3f7184f
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SeparatedSmallCount_isSectionValue_unique_8766e3f7184f
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T12:05:12.055896+00:00
-- url     : https://prove2.me/theorems/85b51591-a856-45c3-a474-baf84d9c2b53
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Separated Small Count is Section Value unique 8766e3f7184f: P2 M Ground Theory Heights  Heights Hilbert Samuel Separated Small Count is Section Value
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Separated Small Count is Section Value unique 8766e3f7184f construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Separated Small Count is Section Value unique 8766e3f7184f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSeparatedSmallCount.lean#L65-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSeparatedSmallCount.lean#L65-L71

import Mathlib
import Definitions.hex_a3.hex_67.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSeparatedSmallCount
import Definitions.hex_fb.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionLatticeFinite
import Definitions.hex_a8.hex_ee.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLocalRep
import Definitions.hex_6e.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPacking
import Definitions.hex_c2.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSeparatedSmallCount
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
open scoped ENNReal
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.SeparatedSmallCount
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SeparatedSmallCount_isSectionValue_unique_8766e3f7184f {y : (Σ k, ι k) → Ω} {a : K → ℤ} {τ : ℕ} {s : Ω} {z : (Σ k, ι k) → ℂ} {v w : ℂ}
    (hz : z ∈ mcPts (mCoordIdeal y)) (hv : IsSectionValue y a τ s z v) (hw : IsSectionValue y a τ s z w) :
    v = w := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SeparatedSmallCount».«isSectionValue_unique» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SeparatedSmallCount_isSectionValue_unique_8766e3f7184f
