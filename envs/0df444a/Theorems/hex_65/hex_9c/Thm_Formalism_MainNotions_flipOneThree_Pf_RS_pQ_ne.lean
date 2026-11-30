-- Prove2me | Theorems.hex_65.hex_9c.Thm_Formalism_MainNotions_flipOneThree_Pf_RS_pQ_ne
-- name    : Formalism.MainNotions.flipOneThree.Pf.RS.pQ_ne
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:57:12.179131+00:00
-- url     : https://prove2.me/theorems/659c3f30-596f-548c-bff3-4022e8247645
-- title:
--   RS: p Q ne
-- statement:
--   The RS construction uses the p Q ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/MemColSpanIff.lean#L74-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/MemColSpanIff.lean#L74-L77

import Definitions.hex_4d.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_RhoUpperBoundOfEdgeCount
import Definitions.hex_fd.hex_32.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_MemColSpanIff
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

theorem Formalism.MainNotions.flipOneThree.Pf.RS.pQ_ne : (p : R.Qq) ≠ 0 := by sorry
