-- Prove2me | Theorems.hex_9e.hex_2d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageInverse_mem_mCoordIdeal_iff_3516757ce070
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageInverse_mem_mCoordIdeal_iff_3516757ce070
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:19:50.304129+00:00
-- url     : https://prove2.me/theorems/9e2d7b34-697b-5c6b-9c98-b2ca4151e5e2
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Inverse mem m Coord Ideal iff 3516757ce070: P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Inverse mem m Coord Ideal iff
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Inverse mem m Coord Ideal iff 3516757ce070 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Inverse mem m Coord Ideal iff 3516757ce070 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageInverse.lean#L180-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageInverse.lean#L180-L190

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
variable {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageInverse_mem_mCoordIdeal_iff_3516757ce070 (y : (Σ k, ι k) → Ω) {f : MRing ι} {a : K → ℕ} (hf : IsMultiHomog f a) :
    f ∈ mCoordIdeal y ↔ aeval y f = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BlockImageInverse».«mem_mCoordIdeal_iff» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageInverse_mem_mCoordIdeal_iff_3516757ce070
