-- Prove2me | Theorems.hex_4e.hex_e4.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockOldPartSurj_homog_zero_970c0d409455
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockOldPartSurj_homog_zero_970c0d409455
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T12:10:20.062722+00:00
-- url     : https://prove2.me/theorems/4ee48361-90f3-560c-9fbe-542fbe7d1bc4
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Old Part Surj homog zero 970c0d409455: P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Old Part Surj homog zero 970c0d4094
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Old Part Surj homog zero 970c0d409455 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Old Part Surj homog zero 970c0d409455 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockOldPartSurj.lean#L21-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockOldPartSurj.lean#L21-L21

import Mathlib
import Definitions.hex_0e.hex_dd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPowerBlockOldPartSurj
import Definitions.hex_51.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPowerBlockOldPartSurj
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
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.PowerBlockOldPartSurj
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockOldPartSurj_homog_zero_970c0d409455 (a : K → ℕ) : IsMultiHomog (0 : MRing ι) a := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«PowerBlockOldPartSurj».«homog_zero» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockOldPartSurj_homog_zero_970c0d409455
