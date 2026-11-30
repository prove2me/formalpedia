-- Prove2me | Theorems.hex_75.hex_00.Thm_Formalism_BasicNotions_lpFeasible_shift_sub
-- name    : Formalism.BasicNotions.lpFeasible_shift_sub
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T03:33:18.453878+00:00
-- url     : https://prove2.me/theorems/75006003-c045-503f-9bc4-eece33eb6361
-- title:
--   Basic Notions: lp Feasible shift sub
-- statement:
--   The Basic Notions construction uses the lp Feasible shift sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/DataForced.lean#L78-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/DataForced.lean#L78-L87

import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_bd.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_IsResidueClassZero
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions
open Formalism.FrobeniusOrbits Formalism.MainNotions.G
open scoped BigOperators

theorem Formalism.BasicNotions.lpFeasible_shift_sub (l d : ℕ) [NeZero d] (Ds : ZMod d → ℝ) (c : ZMod d) :
    lpFeasible l d (fun s => Ds (s + c)) ⊆ lpFeasible l d Ds := by sorry
