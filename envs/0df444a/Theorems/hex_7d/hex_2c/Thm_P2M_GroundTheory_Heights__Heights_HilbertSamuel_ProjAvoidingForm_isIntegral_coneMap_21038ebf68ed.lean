-- Prove2me | Theorems.hex_7d.hex_2c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjAvoidingForm_isIntegral_coneMap_21038ebf68ed
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjAvoidingForm_isIntegral_coneMap_21038ebf68ed
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:24:36.945123+00:00
-- url     : https://prove2.me/theorems/7d2cb1b4-bd04-582e-ad67-4cdc2519c84a
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Avoiding Form is Integral cone Map 21038ebf68ed: P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Avoiding Form is Integral cone Map 2103
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Avoiding Form is Integral cone Map 21038ebf68ed construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Avoiding Form is Integral cone Map 21038ebf68ed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ExistsHomogeneousComponentNeZero.lean#L205-L216
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ExistsHomogeneousComponentNeZero.lean#L205-L216

import Mathlib
import Definitions.hex_e7.hex_0d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSegreArith
import Definitions.hex_27.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_LemCone
import Definitions.hex_8e.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterGoodB
import Definitions.hex_62.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ExistsHomogeneousComponentNeZero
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.ProjAvoidingForm
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Ω : Type} [Field Ω]
variable [CharZero Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjAvoidingForm_isIntegral_coneMap_21038ebf68ed {J : Type} (x : J → Ω) (S : Subalgebra ℚ (Polynomial Ω))
    (hX : ∀ i, IsIntegral S (Polynomial.C (x i) * Polynomial.X)) (P : MvPolynomial J ℚ) :
    IsIntegral S (coneMap ℚ x P) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ProjAvoidingForm».«isIntegral_coneMap» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjAvoidingForm_isIntegral_coneMap_21038ebf68ed
