-- Prove2me | Theorems.hex_d9.hex_0c.Thm_Formalism_MainNotions_DIV_Inh_nonempty_boundary_local_iff
-- name    : Formalism.MainNotions.DIV.Inh.nonempty_boundary_local_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:50:49.336262+00:00
-- url     : https://prove2.me/theorems/d90cb84e-4047-5b5c-938d-92e003fa84c5
-- title:
--   Inh: nonempty boundary local iff
-- statement:
--   The Inh construction uses the nonempty boundary local iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/NonemptyBoundaryLocalIff.lean#L271-L273
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/NonemptyBoundaryLocalIff.lean#L271-L273

import Definitions.hex_09.hex_6e.Def_Formalism_SharpRestriction_Divisibility_BoundaryLocalData
import Definitions.hex_8b.hex_e2.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_NonemptyBoundaryLocalIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Inh
open Formalism.BasicNotions NumberField Formalism.MainNotions

theorem Formalism.MainNotions.DIV.Inh.nonempty_boundary_local_iff (D : D7) {r j p : ℕ} (L : ModuliIntegralCharts.Loc D r j p) :
    Nonempty (BoundaryLocalData.LocB D L) ↔ LocBHyp D L := by sorry
