-- Prove2me | Theorems.hex_7a.hex_87.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LocalRep_isMultiHomog_X_a3004688179a
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_LocalRep_isMultiHomog_X_a3004688179a
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:13:20.596213+00:00
-- url     : https://prove2.me/theorems/7a8764be-b242-45d5-9e7e-6e2e2a39f108
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Local Rep is Multi Homog X a3004688179a: P2 M Ground Theory Heights  Heights Hilbert Samuel Local Rep is Multi Homog X a3004688179a
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Local Rep is Multi Homog X a3004688179a construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Local Rep is Multi Homog X a3004688179a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLocalRep.lean#L47-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLocalRep.lean#L47-L57

import Mathlib
import Definitions.hex_e3.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLocalRep
import Definitions.hex_a8.hex_ee.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLocalRep
import Theorems.hex_a5.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_isMultiHomog_X_ea0bbc06efc1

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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.LocalRep
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
omit [Fintype K]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_LocalRep_isMultiHomog_X_a3004688179a [DecidableEq K] (k : K) (i : ι k) :
    IsMultiHomog (X ⟨k, i⟩ : MRing ι) (Pi.single k 1) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«LocalRep».«isMultiHomog_X» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_LocalRep_isMultiHomog_X_a3004688179a
