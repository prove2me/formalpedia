-- Prove2me | Theorems.hex_d0.hex_1f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionsSeparated_isMultiHomog_add_af73725559f5
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionsSeparated_isMultiHomog_add_af73725559f5
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:26:21.184202+00:00
-- url     : https://prove2.me/theorems/d01f6c3c-c34f-5848-8ce6-a0c05b51aa88
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Small Sections Separated is Multi Homog add af73725559f5: P2 M Ground Theory Heights  Heights Hilbert Samuel Small Sections Separated is Multi Homog
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Small Sections Separated is Multi Homog add af73725559f5 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Small Sections Separated is Multi Homog add af73725559f5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSmallSectionsSeparated.lean#L34-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSmallSectionsSeparated.lean#L34-L40

import Mathlib
import Definitions.hex_2f.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSmallSectionsSeparated
import Definitions.hex_61.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGridSeparation
import Definitions.hex_60.hex_8b.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PConeTrdeg
import Definitions.hex_59.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSmallSectionsSeparated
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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MvPolynomial
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.SmallSectionsSeparated
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionsSeparated_isMultiHomog_add_af73725559f5 {f g : MRing ι} {a : K → ℕ} (hf : IsMultiHomog f a) (hg : IsMultiHomog g a) :
    IsMultiHomog (f + g) a := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SmallSectionsSeparated».«isMultiHomog_add» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionsSeparated_isMultiHomog_add_af73725559f5
