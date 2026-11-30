-- Prove2me | Theorems.hex_cf.hex_d1.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_exp_div_ge_of_one_le_601fb7a316b4
-- name    : P2M_GroundTheory_Heights__Heights_EffectiveHS_exp_div_ge_of_one_le_601fb7a316b4
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T02:21:00.320712+00:00
-- url     : https://prove2.me/theorems/cfd178cf-51aa-4df6-b066-d05304f914f2
-- title:
--   P2 M Ground Theory Heights  Heights Effective HS exp div ge of one le 601fb7a316b4: P2 M Ground Theory Heights  Heights Effective HS exp div ge of one le 601fb7a316b4
-- statement:
--   The P2 M Ground Theory Heights  Heights Effective HS exp div ge of one le 601fb7a316b4 construction uses the P2 M Ground Theory Heights  Heights Effective HS exp div ge of one le 601fb7a316b4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/PCurvature.lean#L46-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/PCurvature.lean#L46-L64

import Mathlib
import Definitions.hex_30.hex_4a.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_PCurvature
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
open Real

theorem P2M_GroundTheory_Heights__Heights_EffectiveHS_exp_div_ge_of_one_le_601fb7a316b4 {x D : ℝ} (hx : 1 ≤ x) (hD : 1 ≤ D) :
    exp (D - 1) / 2 ≤ exp (D * x) / ((x + 1) ^ 2 + curvEta x) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«EffectiveHS».«exp_div_ge_of_one_le» := P2M_GroundTheory_Heights__Heights_EffectiveHS_exp_div_ge_of_one_le_601fb7a316b4
