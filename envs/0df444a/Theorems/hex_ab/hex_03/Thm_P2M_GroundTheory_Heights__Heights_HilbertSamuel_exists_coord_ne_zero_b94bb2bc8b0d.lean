-- Prove2me | Theorems.hex_ab.hex_03.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_exists_coord_ne_zero_b94bb2bc8b0d
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_exists_coord_ne_zero_b94bb2bc8b0d
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:26:57.76191+00:00
-- url     : https://prove2.me/theorems/ab03ae03-d65a-5b63-887d-3a9192d82a8f
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel exists coord ne zero b94bb2bc8b0d: P2 M Ground Theory Heights  Heights Hilbert Samuel exists coord ne zero b94bb2bc8b0d
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel exists coord ne zero b94bb2bc8b0d construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel exists coord ne zero b94bb2bc8b0d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ExistsCoordNeZero.lean#L82-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ExistsCoordNeZero.lean#L82-L88

import Mathlib
import Definitions.hex_70.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionRing
import Definitions.hex_b8.hex_eb.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ExistsCoordNeZero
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
noncomputable section
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_exists_coord_ne_zero_b94bb2bc8b0d {y : (Σ k, ι k) → Ω} {d : ℕ} (hV : IsArithVar (mCoordIdeal y) d) (k : K) :
    ∃ i, y ⟨k, i⟩ ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«exists_coord_ne_zero» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_exists_coord_ne_zero_b94bb2bc8b0d
