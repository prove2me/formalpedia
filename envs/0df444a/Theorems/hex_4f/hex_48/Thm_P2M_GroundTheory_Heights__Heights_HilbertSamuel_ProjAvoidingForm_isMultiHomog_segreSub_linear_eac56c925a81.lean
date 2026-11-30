-- Prove2me | Theorems.hex_4f.hex_48.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjAvoidingForm_isMultiHomog_segreSub_linear_eac56c925a81
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjAvoidingForm_isMultiHomog_segreSub_linear_eac56c925a81
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:24:37.793649+00:00
-- url     : https://prove2.me/theorems/4f4892c6-fce5-5fb3-959c-063e2285117b
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Avoiding Form is Multi Homog segre Sub linear eac56c925a81: P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Avoiding Form is Multi Homog
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Avoiding Form is Multi Homog segre Sub linear eac56c925a81 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Avoiding Form is Multi Homog segre Sub linear eac56c925a81 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ExistsHomogeneousComponentNeZero.lean#L117-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ExistsHomogeneousComponentNeZero.lean#L117-L122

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
variable [DecidableEq K]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjAvoidingForm_isMultiHomog_segreSub_linear_eac56c925a81 (n : Ix ((k : K) → ι k) → ℤ) :
    IsMultiHomog (segreSub (∑ i, C (n i) * X i)) (fun _ : K => 1) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ProjAvoidingForm».«isMultiHomog_segreSub_linear» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjAvoidingForm_isMultiHomog_segreSub_linear_eac56c925a81
