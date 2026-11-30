-- Prove2me | Theorems.hex_c6.hex_39.Thm_GroundTheory_Automorphic_GJGlobal_isBigO_indicator_atTop
-- name    : GroundTheory.Automorphic.GJGlobal.isBigO_indicator_atTop
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:43:02.396912+00:00
-- url     : https://prove2.me/theorems/c639feac-8643-40c5-9c46-1fd467750944
-- title:
--   GJGlobal: is Big O indicator at Top
-- statement:
--   The GJGlobal construction uses the is Big O indicator at Top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalEntire.lean#L26-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalEntire.lean#L26-L30

import Mathlib
import Definitions.hex_e1.hex_59.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalEntire
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Asymptotics Complex
open scoped Topology
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJGlobal
variable {J J' : ℝ → ℂ}

theorem GroundTheory.Automorphic.GJGlobal.isBigO_indicator_atTop {A : Set ℝ} (hA : A ∈ atTop) {a : ℝ}
    (h : J =O[atTop] (· ^ (-a))) : A.indicator J =O[atTop] (· ^ (-a)) := by sorry
