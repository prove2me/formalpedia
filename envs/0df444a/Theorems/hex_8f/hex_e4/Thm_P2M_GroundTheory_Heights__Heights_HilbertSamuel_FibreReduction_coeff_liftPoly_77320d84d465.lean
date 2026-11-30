-- Prove2me | Theorems.hex_8f.hex_e4.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_coeff_liftPoly_77320d84d465
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_coeff_liftPoly_77320d84d465
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T16:27:36.608069+00:00
-- url     : https://prove2.me/theorems/8fe48290-ffe5-5a23-9875-f2fa2ec61239
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Reduction coeff lift Poly 77320d84d465: P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Reduction coeff lift Poly 77320d84d465
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Reduction coeff lift Poly 77320d84d465 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Reduction coeff lift Poly 77320d84d465 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PReductionComplex.lean#L86-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PReductionComplex.lean#L86-L95

import Mathlib
import Definitions.hex_50.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsReductionComplex
import Definitions.hex_b9.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PReductionComplex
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.FibreReduction
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
variable (p : ℕ)

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_coeff_liftPoly_77320d84d465 (F : MRingOver (ZMod p) ι) (d : (Σ k, ι k) →₀ ℕ) :
    coeff d (liftPoly p F) = ((coeff d F).val : ℤ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«FibreReduction».«coeff_liftPoly» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_coeff_liftPoly_77320d84d465
