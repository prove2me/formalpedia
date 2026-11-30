-- Prove2me | Theorems.hex_58.hex_ea.Thm_GroundTheory_Automorphic_GJGlobal_mellinConvergent_indicator
-- name    : GroundTheory.Automorphic.GJGlobal.mellinConvergent_indicator
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:42:41.197805+00:00
-- url     : https://prove2.me/theorems/58eaac2b-ac67-533d-995b-8d72ab5cbdba
-- title:
--   GJGlobal: mellin Convergent indicator
-- statement:
--   The GJGlobal construction uses the mellin Convergent indicator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalEntire.lean#L45-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalEntire.lean#L45-L53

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

theorem GroundTheory.Automorphic.GJGlobal.mellinConvergent_indicator {A : Set ℝ} (hA : MeasurableSet A) {w : ℂ}
    (hc : MellinConvergent J w) : MellinConvergent (A.indicator J) w := by sorry
