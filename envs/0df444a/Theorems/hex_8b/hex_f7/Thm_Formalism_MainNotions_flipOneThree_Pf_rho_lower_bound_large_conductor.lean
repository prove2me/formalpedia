-- Prove2me | Theorems.hex_8b.hex_f7.Thm_Formalism_MainNotions_flipOneThree_Pf_rho_lower_bound_large_conductor
-- name    : Formalism.MainNotions.flipOneThree.Pf.rho_lower_bound_large_conductor
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:18:29.720074+00:00
-- url     : https://prove2.me/theorems/8bf723b2-de83-4e0c-a678-b270304c56ac
-- title:
--   Pf: rho lower bound large conductor
-- statement:
--   The Pf construction uses the rho lower bound large conductor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/RhoUpperBoundSmallDepth.lean#L316-L317
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/RhoUpperBoundSmallDepth.lean#L316-L317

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

theorem Formalism.MainNotions.flipOneThree.Pf.rho_lower_bound_large_conductor : RhoLowerBoundLargeConductor := by sorry
