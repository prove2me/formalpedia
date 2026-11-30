-- Prove2me | Theorems.hex_5c.hex_ca.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageChi_fwdQ_map_e695b0bd410b
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageChi_fwdQ_map_e695b0bd410b
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:22:35.816025+00:00
-- url     : https://prove2.me/theorems/5ccaf19f-aa9f-4168-b5d1-ec5be337b19c
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Chi fwd Q map e695b0bd410b: P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Chi fwd Q map e695b0bd410b
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Chi fwd Q map e695b0bd410b construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Chi fwd Q map e695b0bd410b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageChi.lean#L43-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageChi.lean#L43-L45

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageChi_fwdQ_map_e695b0bd410b (k₀ : K) (N : Matrix (ι k₀) (Ix (Fin r)) ℤ) (f : MRing ι) :
    fwdQ k₀ N (map (Int.castRingHom ℚ) f) = map (Int.castRingHom ℚ) (fwd k₀ N f) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BlockImageChi».«fwdQ_map» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageChi_fwdQ_map_e695b0bd410b
