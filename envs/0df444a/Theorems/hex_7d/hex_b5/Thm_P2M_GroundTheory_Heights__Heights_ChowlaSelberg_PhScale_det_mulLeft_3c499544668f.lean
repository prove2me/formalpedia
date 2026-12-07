-- Prove2me | Theorems.hex_7d.hex_b5.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_PhScale_det_mulLeft_3c499544668f
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_PhScale_det_mulLeft_3c499544668f
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:03:32.093533+00:00
-- url     : https://prove2.me/theorems/7db56c70-d90d-5665-94ad-9e8fe8a0f934
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg Ph Scale det mul Left 3c499544668f: P2 M Ground Theory Heights  Heights Chowla Selberg Ph Scale det mul Left 3c499544668f
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg Ph Scale det mul Left 3c499544668f construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg Ph Scale det mul Left 3c499544668f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PPhScale.lean#L46-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PPhScale.lean#L46-L48

import Mathlib
import Definitions.hex_67.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_Statements
import Definitions.hex_99.hex_30.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PPhScale
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ChowlaSelberg
open GroundTheory.Global.Elliptic
noncomputable section
open GroundTheory.Heights₂.Heights.ChowlaSelberg.PhScale

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_PhScale_det_mulLeft_3c499544668f (c : ℂ) : LinearMap.det (LinearMap.mulLeft ℝ c) = ‖c‖ ^ 2 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«PhScale».«det_mulLeft» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_PhScale_det_mulLeft_3c499544668f
