-- Prove2me | Theorems.hex_9f.hex_30.Thm_Formalism_MainNotions_flipOneThree_Pf_colSpan_mul_le
-- name    : Formalism.MainNotions.flipOneThree.Pf.colSpan_mul_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:58:29.354641+00:00
-- url     : https://prove2.me/theorems/9f302539-1d9d-55a6-8e84-2508ccb51e89
-- title:
--   Pf: col Span mul le
-- statement:
--   The Pf construction uses the col Span mul le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/MemColSpanIff.lean#L29-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/MemColSpanIff.lean#L29-L34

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
variable {W Qq : Type} [CommRing W] [Field Qq] [Algebra W Qq] {k : ℕ}

theorem Formalism.MainNotions.flipOneThree.Pf.colSpan_mul_le (h : Matrix (Fin k) (Fin k) Qq) (N : Matrix (Fin k) (Fin k) W) :
    colSpan W (h * mapM N) ≤ colSpan W h := by sorry
