-- Prove2me | Theorems.hex_93.hex_08.Thm_Formalism_MainNotions_flipOneThree_Pf_RS_unit_of_res_ne
-- name    : Formalism.MainNotions.flipOneThree.Pf.RS.unit_of_res_ne
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:57:00.101439+00:00
-- url     : https://prove2.me/theorems/9308e1a8-7da9-5a9a-a7c6-41cdd577950d
-- title:
--   RS: unit of res ne
-- statement:
--   The RS construction uses the unit of res ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/RhoUpperBoundSmallDepth.lean#L18-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/RhoUpperBoundSmallDepth.lean#L18-L24

import Definitions.hex_c0.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_MapMDetUnit
import Definitions.hex_ad.hex_c9.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_RhoUpperBoundSmallDepth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.LatticeSystems
variable {p n' : ℕ} (R : RS p n') {k : ℕ}

theorem Formalism.MainNotions.flipOneThree.Pf.RS.unit_of_res_ne {x : R.W} (h : R.res x ≠ 0) : IsUnit x := by sorry
