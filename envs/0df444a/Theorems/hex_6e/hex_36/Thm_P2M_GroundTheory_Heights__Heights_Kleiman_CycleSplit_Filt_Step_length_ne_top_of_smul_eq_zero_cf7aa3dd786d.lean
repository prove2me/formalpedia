-- Prove2me | Theorems.hex_6e.hex_36.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_CycleSplit_Filt_Step_length_ne_top_of_smul_eq_zero_cf7aa3dd786d
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_CycleSplit_Filt_Step_length_ne_top_of_smul_eq_zero_cf7aa3dd786d
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:29:21.11174+00:00
-- url     : https://prove2.me/theorems/6e36ba3b-8634-5be6-931c-52bc71454820
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Cycle Split Filt Step length ne top of smul eq zero cf7aa3dd786d: P2 M Ground Theory Heights  Heights Kleiman Cycle Split Filt Step length ne top of smul eq
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Cycle Split Filt Step length ne top of smul eq zero cf7aa3dd786d construction uses the P2 M Ground Theory Heights  Heights Kleiman Cycle Split Filt Step length ne top of smul eq zero cf7aa3dd786d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PCycleSplitFiltStep.lean#L19-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PCycleSplitFiltStep.lean#L19-L30

import Mathlib
import Definitions.hex_f1.hex_8e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CycleSplitFiltStepSt
import Definitions.hex_ff.hex_20.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_GenericPointSectionHypotheses
import Definitions.hex_24.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistAlg
import Definitions.hex_02.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSectionCountDropFiltStep
import Definitions.hex_d1.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSurjectiveClosed
import Definitions.hex_e7.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PCycleSplitFiltStep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial Filter
noncomputable section
universe u w
open GroundTheory.Heights₂.Heights.Kleiman.CycleSplit GroundTheory.Heights₂.Heights.Kleiman.CycleSplit.Filt GroundTheory.Heights₂.Heights.Kleiman.CycleSplit.Filt.Step

theorem P2M_GroundTheory_Heights__Heights_Kleiman_CycleSplit_Filt_Step_length_ne_top_of_smul_eq_zero_cf7aa3dd786d {S : Type u} [CommRing S] {T : Type w} [AddCommGroup T] [Module S T]
    [Module.Finite S T] (𝔪 : Ideal S) [𝔪.IsMaximal] (h : ∀ a ∈ 𝔪, ∀ t : T, a • t = 0) :
    Module.length S T ≠ ⊤ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«CycleSplit».«Filt».«Step».«length_ne_top_of_smul_eq_zero» := P2M_GroundTheory_Heights__Heights_Kleiman_CycleSplit_Filt_Step_length_ne_top_of_smul_eq_zero_cf7aa3dd786d
