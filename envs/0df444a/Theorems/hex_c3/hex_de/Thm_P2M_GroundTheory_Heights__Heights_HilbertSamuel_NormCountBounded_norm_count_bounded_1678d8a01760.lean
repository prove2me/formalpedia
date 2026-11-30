-- Prove2me | Theorems.hex_c3.hex_de.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_NormCountBounded_norm_count_bounded_1678d8a01760
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_NormCountBounded_norm_count_bounded_1678d8a01760
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:24:33.257931+00:00
-- url     : https://prove2.me/theorems/c3de5913-b06f-5b96-a738-176f437f9334
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Norm Count Bounded norm count bounded 1678d8a01760: P2 M Ground Theory Heights  Heights Hilbert Samuel Norm Count Bounded norm count bounded 1678d8a0
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Norm Count Bounded norm count bounded 1678d8a01760 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Norm Count Bounded norm count bounded 1678d8a01760 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/CharacterNondegenerate.lean#L89-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/CharacterNondegenerate.lean#L89-L103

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
variable {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_NormCountBounded_norm_count_bounded_1678d8a01760 {h : ℕ → ℝ} {C : ℝ} (D : ℕ) (hC : ∀ τ, h τ ≤ C * ((τ : ℝ) + 1) ^ (D + 1)) :
    ∃ B, ∀ᶠ τ in atTop, h τ / ((τ : ℝ) ^ (D + 1) / ((D + 1).factorial : ℝ)) ≤ B := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«NormCountBounded».«norm_count_bounded» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_NormCountBounded_norm_count_bounded_1678d8a01760
