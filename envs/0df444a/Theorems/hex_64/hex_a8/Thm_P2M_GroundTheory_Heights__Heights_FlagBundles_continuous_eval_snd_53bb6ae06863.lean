-- Prove2me | Theorems.hex_64.hex_a8.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_continuous_eval_snd_53bb6ae06863
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_continuous_eval_snd_53bb6ae06863
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:00:35.596733+00:00
-- url     : https://prove2.me/theorems/64a88c49-62da-42c6-bf84-4bfdef9e5d1e
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles continuous eval snd 53bb6ae06863: P2 M Ground Theory Heights  Heights Flag Bundles continuous eval snd 53bb6ae06863
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles continuous eval snd 53bb6ae06863 construction uses the P2 M Ground Theory Heights  Heights Flag Bundles continuous eval snd 53bb6ae06863 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PGHatIdentity.lean#L58-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PGHatIdentity.lean#L58-L60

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

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_continuous_eval_snd_53bb6ae06863 (P : MvPolynomial (Fin 2) ℝ) (s : ℝ) :
    Continuous fun u => eval ![s, u] P := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«continuous_eval_snd» := P2M_GroundTheory_Heights__Heights_FlagBundles_continuous_eval_snd_53bb6ae06863
