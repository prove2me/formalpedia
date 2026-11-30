-- Prove2me | Theorems.hex_bf.hex_33.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_example_curveForm_hyps_bcbe73f7df23
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_example_curveForm_hyps_bcbe73f7df23
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T02:21:03.414973+00:00
-- url     : https://prove2.me/theorems/bf33bb55-7e64-4645-bdc4-460c2df0d5ed
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles example curve Form hyps bcbe73f7df23: P2 M Ground Theory Heights  Heights Flag Bundles example curve Form hyps bcbe73f7df23
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles example curve Form hyps bcbe73f7df23 construction uses the P2 M Ground Theory Heights  Heights Flag Bundles example curve Form hyps bcbe73f7df23 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/Statements.lean#L349-L350
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/Statements.lean#L349-L350

import Mathlib
import Definitions.hex_c4.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyChern
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlagBundles
open MvPolynomial MeasureTheory Finset
open scoped InnerProductSpace ComplexConjugate Matrix
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_example_curveForm_hyps_bcbe73f7df23 : ContDiff ℝ 2 (fun z : ℂ => ‖z‖ ^ 2) ∧ ‖(0 : ℂ)‖ < 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«example_curveForm_hyps» := P2M_GroundTheory_Heights__Heights_FlagBundles_example_curveForm_hyps_bcbe73f7df23
