-- Prove2me | Theorems.hex_5f.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionsSeparated_isMultiHomog_mul_a6da7720c3b3
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionsSeparated_isMultiHomog_mul_a6da7720c3b3
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:18:17.541005+00:00
-- url     : https://prove2.me/theorems/5fb134b4-2ed5-5580-9c0d-02866d6cf7d4
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Small Sections Separated is Multi Homog mul a6da7720c3b3: P2 M Ground Theory Heights  Heights Hilbert Samuel Small Sections Separated is Multi Homog
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Small Sections Separated is Multi Homog mul a6da7720c3b3 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Small Sections Separated is Multi Homog mul a6da7720c3b3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSmallSectionsSeparated.lean#L19-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSmallSectionsSeparated.lean#L19-L24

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionsSeparated_isMultiHomog_mul_a6da7720c3b3 {f g : MRing ι} {a b : K → ℕ} (hf : IsMultiHomog f a) (hg : IsMultiHomog g b) :
    IsMultiHomog (f * g) (a + b) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SmallSectionsSeparated».«isMultiHomog_mul» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionsSeparated_isMultiHomog_mul_a6da7720c3b3
