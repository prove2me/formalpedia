-- Prove2me | Theorems.hex_52.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_exists_lower_c1c230e75b6a
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_exists_lower_c1c230e75b6a
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:11:39.67883+00:00
-- url     : https://prove2.me/theorems/526f6d3e-5628-5880-9b23-c567c762337d
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Section Bounded exists lower c1c230e75b6a: P2 M Ground Theory Heights  Heights Hilbert Samuel Section Bounded exists lower c1c230e75b6a
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Section Bounded exists lower c1c230e75b6a construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Section Bounded exists lower c1c230e75b6a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionBounded.lean#L276-L366
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionBounded.lean#L276-L366

import Mathlib
import Definitions.hex_70.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionRing
import Definitions.hex_c6.hex_2e.Def_GroundTheory_PowerSubgroups_CountableNeighbourhoods_PSectionBoundedCountable
import Definitions.hex_65.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionBounded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.SectionBounded
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_exists_lower_c1c230e75b6a (y : (Σ k, ι k) → Ω) (A : HermLine ι) (q : ℕ) (w : Fin q → Ω)
    (hw : ∀ j, w j ∈ chartLat y A.a 1) (hgen : KH.GeneratesOn y A.a w)
    (hsm : ∀ j, IsSmallH (mCoordIdeal y) y A 1 (w j)) (c : ∀ k, ι k) (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ mcPts (mCoordIdeal y), (∀ k i, ‖z ⟨k, i⟩‖ ≤ ‖z ⟨k, c k⟩‖) →
      (∀ k, z ⟨k, c k⟩ ≠ 0) → ∏ k, ‖z ⟨k, c k⟩‖ ^ A.a k ≤ M * A.h z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SectionBounded».«exists_lower» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_exists_lower_c1c230e75b6a
