-- Prove2me | Theorems.hex_5f.hex_a9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageChi_backQ_map_d9827a08def4
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageChi_backQ_map_d9827a08def4
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:16:37.409848+00:00
-- url     : https://prove2.me/theorems/5fa93bd7-bec7-5aa3-9f10-964c19a5b8f1
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Chi back Q map d9827a08def4: P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Chi back Q map d9827a08def4
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Chi back Q map d9827a08def4 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Chi back Q map d9827a08def4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageChi.lean#L54-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageChi.lean#L54-L56

import Mathlib
import Definitions.hex_fb.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockImageChi
import Definitions.hex_64.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockImageTop
import Definitions.hex_e5.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PResChiIndex
import Definitions.hex_56.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockImageChi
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MeasureTheory
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.BlockImageChi
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] {r : ℕ}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageChi_backQ_map_d9827a08def4 (k₀ : K) (M : Matrix (Ix (Fin r)) (ι k₀) ℤ) (g : MvPolynomial (Ix (Fin r)) ℤ) :
    backQ k₀ M (map (Int.castRingHom ℚ) g) = map (Int.castRingHom ℚ) (back k₀ M g) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BlockImageChi».«backQ_map» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageChi_backQ_map_d9827a08def4
