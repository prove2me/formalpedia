-- Prove2me | Theorems.hex_69.hex_aa.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_map_monomial_one_1b44b87f2f87
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_map_monomial_one_1b44b87f2f87
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T16:27:16.48819+00:00
-- url     : https://prove2.me/theorems/69aaaeb9-f8e9-51e5-9da5-5de92abe43b6
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Reduction map monomial one 1b44b87f2f87: P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Reduction map monomial one 1b44b87f2f87
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Reduction map monomial one 1b44b87f2f87 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Reduction map monomial one 1b44b87f2f87 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PReductionComplex.lean#L73-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PReductionComplex.lean#L73-L75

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_map_monomial_one_1b44b87f2f87 (d : (Σ k, ι k) →₀ ℕ) :
    MvPolynomial.map (Int.castRingHom (ZMod p)) (monomial d 1 : MRingOver ℤ ι) = monomial d 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«FibreReduction».«map_monomial_one» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_map_monomial_one_1b44b87f2f87
