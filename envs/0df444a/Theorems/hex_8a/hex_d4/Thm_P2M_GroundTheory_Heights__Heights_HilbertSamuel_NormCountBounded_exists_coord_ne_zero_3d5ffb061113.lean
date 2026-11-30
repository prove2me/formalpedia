-- Prove2me | Theorems.hex_8a.hex_d4.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_NormCountBounded_exists_coord_ne_zero_3d5ffb061113
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_NormCountBounded_exists_coord_ne_zero_3d5ffb061113
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:24:33.582132+00:00
-- url     : https://prove2.me/theorems/8ad4647e-f397-56eb-94e3-13f883d2288e
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Norm Count Bounded exists coord ne zero 3d5ffb061113: P2 M Ground Theory Heights  Heights Hilbert Samuel Norm Count Bounded exists coord ne zero 3d5f
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Norm Count Bounded exists coord ne zero 3d5ffb061113 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Norm Count Bounded exists coord ne zero 3d5ffb061113 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/CharacterNondegenerate.lean#L18-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/CharacterNondegenerate.lean#L18-L23

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_e1.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBirationalCoordinates
import Definitions.hex_fc.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_CharacterNondegenerate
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.NormCountBounded
variable {Ω : Type} [Field Ω] {κ : Type} [Fintype κ]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_NormCountBounded_exists_coord_ne_zero_3d5ffb061113 {x : Ix κ → Ω} {d : ℕ} (h : IsArithVar (mCoordIdeal (ι := GlobalTheory κ) x) d) :
    ∃ c : κ, x ⟨(), c⟩ ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«NormCountBounded».«exists_coord_ne_zero» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_NormCountBounded_exists_coord_ne_zero_3d5ffb061113
