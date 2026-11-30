-- Prove2me | Theorems.hex_83.hex_24.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_Veronese_pairVal_smul_98516913ae7e
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_Veronese_pairVal_smul_98516913ae7e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:27:59.202194+00:00
-- url     : https://prove2.me/theorems/83247e18-e54b-557d-9c11-69ae4686d81c
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese pair Val smul 98516913ae7e: P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese pair Val smul 98516913ae7e
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese pair Val smul 98516913ae7e construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese pair Val smul 98516913ae7e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSecondVeronese.lean#L102-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSecondVeronese.lean#L102-L124

import Mathlib
import Definitions.hex_66.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSecondVeronese
import Definitions.hex_5d.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSecondVeroneseParts
import Definitions.hex_2b.hex_2c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSecondVeronese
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory MeasureTheory
open scoped ComplexConjugate
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.Veronese

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_Veronese_pairVal_smul_98516913ae7e {D n : ℕ} {b b' : MvPolynomial (Ix (Idx D)) ℚ}
    (hb : ∃ f : MvPolynomial (Ix (Idx D)) ℤ, f.IsHomogeneous n ∧ b = MvPolynomial.map (Int.castRingHom ℚ) f)
    (hb' : ∃ f : MvPolynomial (Ix (Idx D)) ℤ, f.IsHomogeneous n ∧ b' = MvPolynomial.map (Int.castRingHom ℚ) f)
    (c : ℂ) (z : Ix (Idx D) → ℂ) (hc : c ≠ 0) :
    pairVal (metric D) n b b' (c • z) = pairVal (metric D) n b b' z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«Veronese».«pairVal_smul» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_Veronese_pairVal_smul_98516913ae7e
