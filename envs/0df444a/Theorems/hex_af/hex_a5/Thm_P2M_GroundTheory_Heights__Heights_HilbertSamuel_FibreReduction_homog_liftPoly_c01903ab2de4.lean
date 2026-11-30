-- Prove2me | Theorems.hex_af.hex_a5.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_homog_liftPoly_c01903ab2de4
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_homog_liftPoly_c01903ab2de4
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:19:34.8096+00:00
-- url     : https://prove2.me/theorems/afa5cc60-efab-5d19-9ca8-19abc274b281
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Reduction homog lift Poly c01903ab2de4: P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Reduction homog lift Poly c01903ab2de4
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Reduction homog lift Poly c01903ab2de4 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Reduction homog lift Poly c01903ab2de4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PReductionComplex.lean#L103-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PReductionComplex.lean#L103-L107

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_homog_liftPoly_c01903ab2de4 {F : MRingOver (ZMod p) ι} {a : K → ℕ} (hF : IsMultiHomog F a) :
    IsMultiHomog (liftPoly p F) a := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«FibreReduction».«homog_liftPoly» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_homog_liftPoly_c01903ab2de4
