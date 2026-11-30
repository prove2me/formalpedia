-- Prove2me | Theorems.hex_8f.hex_f8.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_NormCountBounded_liminf_le_limsup_of_le_cf5c6937eaf9
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_NormCountBounded_liminf_le_limsup_of_le_cf5c6937eaf9
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:24:32.358469+00:00
-- url     : https://prove2.me/theorems/8ff87c0c-e2b0-536a-bb2f-525077f6d9d1
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Norm Count Bounded liminf le limsup of le cf5c6937eaf9: P2 M Ground Theory Heights  Heights Hilbert Samuel Norm Count Bounded liminf le limsup of le
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Norm Count Bounded liminf le limsup of le cf5c6937eaf9 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Norm Count Bounded liminf le limsup of le cf5c6937eaf9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/CharacterNondegenerate.lean#L80-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/CharacterNondegenerate.lean#L80-L87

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_NormCountBounded_liminf_le_limsup_of_le_cf5c6937eaf9 {f g : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (hfg : ∀ n, f n ≤ g n)
    (hg : ∃ B, ∀ᶠ n in atTop, g n ≤ B) : liminf f atTop ≤ limsup g atTop := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«NormCountBounded».«liminf_le_limsup_of_le» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_NormCountBounded_liminf_le_limsup_of_le_cf5c6937eaf9
