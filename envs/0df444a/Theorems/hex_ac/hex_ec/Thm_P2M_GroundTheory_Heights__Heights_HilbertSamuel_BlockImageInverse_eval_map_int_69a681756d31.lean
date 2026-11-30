-- Prove2me | Theorems.hex_ac.hex_ec.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageInverse_eval_map_int_69a681756d31
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageInverse_eval_map_int_69a681756d31
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:19:55.954274+00:00
-- url     : https://prove2.me/theorems/acec1e46-e809-5596-a97a-7a0b9a768afe
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Inverse eval map int 69a681756d31: P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Inverse eval map int 69a681756d31
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Inverse eval map int 69a681756d31 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Inverse eval map int 69a681756d31 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageInverse.lean#L165-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageInverse.lean#L165-L167

import Mathlib
import Definitions.hex_1f.hex_33.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockImageInverse
import Definitions.hex_19.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockImageInverse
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.BlockImageInverse
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageInverse_eval_map_int_69a681756d31 {σ : Type*} (z : σ → ℂ) (f : MvPolynomial σ ℤ) :
    eval z (map (Int.castRingHom ℂ) f) = aeval z f := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BlockImageInverse».«eval_map_int» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageInverse_eval_map_int_69a681756d31
