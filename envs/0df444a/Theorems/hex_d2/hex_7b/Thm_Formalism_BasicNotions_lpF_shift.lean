-- Prove2me | Theorems.hex_d2.hex_7b.Thm_Formalism_BasicNotions_lpF_shift
-- name    : Formalism.BasicNotions.lpF_shift
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T03:34:32.478598+00:00
-- url     : https://prove2.me/theorems/d27b6803-5475-5c25-8ab5-3460da612ad1
-- title:
--   Basic Notions: lp F shift
-- statement:
--   The Basic Notions construction uses the lp F shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/DataForced.lean#L89-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/DataForced.lean#L89-L97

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

theorem Formalism.BasicNotions.lpF_shift (l d : ℕ) [NeZero d] (Ds : ZMod d → ℝ) (c : ZMod d) :
    lpF l d (fun s => Ds (s + c)) = lpF l d Ds := by sorry
