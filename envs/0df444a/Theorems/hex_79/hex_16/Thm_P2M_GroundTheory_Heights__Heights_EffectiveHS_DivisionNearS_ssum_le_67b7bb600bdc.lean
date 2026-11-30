-- Prove2me | Theorems.hex_79.hex_16.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionNearS_ssum_le_67b7bb600bdc
-- name    : P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionNearS_ssum_le_67b7bb600bdc
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:56:18.949382+00:00
-- url     : https://prove2.me/theorems/7916406b-2750-5167-b95e-55850b5ce50c
-- title:
--   P2 M Ground Theory Heights  Heights Effective HS Division Near S ssum le 67b7bb600bdc: P2 M Ground Theory Heights  Heights Effective HS Division Near S ssum le 67b7bb600bdc
-- statement:
--   The P2 M Ground Theory Heights  Heights Effective HS Division Near S ssum le 67b7bb600bdc construction uses the P2 M Ground Theory Heights  Heights Effective HS Division Near S ssum le 67b7bb600bdc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PDivisionNearSChart.lean#L111-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PDivisionNearSChart.lean#L111-L123

import Mathlib
import Definitions.hex_6b.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_DivisionSkodaStep
import Definitions.hex_4e.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_PExtNonIntChart
import Definitions.hex_54.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_PExtension
import Definitions.hex_28.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDivisionNearSLocal
import Definitions.hex_0a.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDivisionNearSChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.EffectiveHS
open MeasureTheory Set Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
  GroundTheory.Heights₂.Heights.HilbertSamuel
open scoped ENNReal
noncomputable section
open GroundTheory.Heights₂.Heights.EffectiveHS.DivisionNearS
variable {D : ℕ}
variable (X : EmbDatum D)

theorem P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionNearS_ssum_le_67b7bb600bdc (Z : ZeroDatum X) (j : Fin X.A.n) (x : X.U) :
    ∑ i, ‖Z.s i j x‖ ^ 2 ≤ rSq Z.c * ∑ k, ‖X.e k j x‖ ^ 2 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«EffectiveHS».«DivisionNearS».«ssum_le» := P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionNearS_ssum_le_67b7bb600bdc
