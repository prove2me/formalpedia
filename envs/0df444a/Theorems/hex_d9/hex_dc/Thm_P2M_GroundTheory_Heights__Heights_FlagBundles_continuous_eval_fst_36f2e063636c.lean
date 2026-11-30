-- Prove2me | Theorems.hex_d9.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_continuous_eval_fst_36f2e063636c
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_continuous_eval_fst_36f2e063636c
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:00:29.251887+00:00
-- url     : https://prove2.me/theorems/d9dc5818-8cbb-43a9-b5cb-9bcecd97b213
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles continuous eval fst 36f2e063636c: P2 M Ground Theory Heights  Heights Flag Bundles continuous eval fst 36f2e063636c
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles continuous eval fst 36f2e063636c construction uses the P2 M Ground Theory Heights  Heights Flag Bundles continuous eval fst 36f2e063636c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PGHatIdentity.lean#L54-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PGHatIdentity.lean#L54-L56

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_61.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PGHatIdentity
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
open MvPolynomial
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_continuous_eval_fst_36f2e063636c (P : MvPolynomial (Fin 2) ℝ) (t : ℝ) :
    Continuous fun u => eval ![u, t] P := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«continuous_eval_fst» := P2M_GroundTheory_Heights__Heights_FlagBundles_continuous_eval_fst_36f2e063636c
