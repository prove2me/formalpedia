-- Prove2me | Theorems.hex_4b.hex_7c.Thm_Formalism_MainNotions_DIV_Inh_exists_lin
-- name    : Formalism.MainNotions.DIV.Inh.exists_lin
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:18:42.748397+00:00
-- url     : https://prove2.me/theorems/4b7c3079-6d46-5c2f-8327-b703a88225a5
-- title:
--   Inh: exists lin
-- statement:
--   The Inh construction uses the exists lin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/NonemptyBoundaryLocalIff.lean#L106-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/NonemptyBoundaryLocalIff.lean#L106-L116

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

theorem Formalism.MainNotions.DIV.Inh.exists_lin {K V W : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] {v : V}
    (hv : v ≠ 0) (w : W) : ∃ f : V →ₗ[K] W, f v = w := by sorry
