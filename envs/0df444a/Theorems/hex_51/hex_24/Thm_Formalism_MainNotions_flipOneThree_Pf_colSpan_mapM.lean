-- Prove2me | Theorems.hex_51.hex_24.Thm_Formalism_MainNotions_flipOneThree_Pf_colSpan_mapM
-- name    : Formalism.MainNotions.flipOneThree.Pf.colSpan_mapM
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:07:26.585059+00:00
-- url     : https://prove2.me/theorems/512499d2-033f-56a6-b120-0313afe5f477
-- title:
--   Pf: col Span map M
-- statement:
--   The Pf construction uses the col Span map M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/MapMDetUnit.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/MapMDetUnit.lean#L19-L22

import Definitions.hex_fd.hex_32.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_MemColSpanIff
import Definitions.hex_c0.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_MapMDetUnit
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

theorem Formalism.MainNotions.flipOneThree.Pf.colSpan_mapM (V : Matrix (Fin k) (Fin k) R.W) (hV : IsUnit V.det) :
    colSpan R.W (mapM (Qq := R.Qq) V) = colSpan R.W (1 : Matrix (Fin k) (Fin k) R.Qq) := by sorry
