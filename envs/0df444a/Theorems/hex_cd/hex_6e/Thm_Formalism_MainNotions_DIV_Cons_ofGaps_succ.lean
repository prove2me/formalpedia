-- Prove2me | Theorems.hex_cd.hex_6e.Thm_Formalism_MainNotions_DIV_Cons_ofGaps_succ
-- name    : Formalism.MainNotions.DIV.Cons.ofGaps_succ
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T10:10:14.938865+00:00
-- url     : https://prove2.me/theorems/cd6eaeb1-9d8c-4cc7-b774-9e1eb08c5196
-- title:
--   Cons: of Gaps succ
-- statement:
--   The Cons construction uses the of Gaps succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/AbelianOpenPart/KaSmallNonpos.lean#L23-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/AbelianOpenPart/KaSmallNonpos.lean#L23-L33

import Mathlib
import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_6a.hex_9c.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_LiftErrorLocal
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_42.hex_d5.Def_Formalism_LocalRingCardinality_DataParamsT
import Definitions.hex_6c.hex_b2.Def_Formalism_SharpRestriction_Divisibility_AbelianOpenPart_KaSmallNonpos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Cons
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions

theorem Formalism.MainNotions.DIV.Cons.ofGaps_succ {p : ℕ} (g : Fin p → ℕ) (i : Fin p) (h : i.1 + 1 < p) :
    ofGaps g i = g i + ofGaps g ⟨i.1 + 1, h⟩ := by sorry
