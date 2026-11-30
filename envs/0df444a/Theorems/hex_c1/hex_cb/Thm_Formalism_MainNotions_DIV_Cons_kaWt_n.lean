-- Prove2me | Theorems.hex_c1.hex_cb.Thm_Formalism_MainNotions_DIV_Cons_kaWt_n
-- name    : Formalism.MainNotions.DIV.Cons.kaWt_n
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T10:43:32.286739+00:00
-- url     : https://prove2.me/theorems/c1cb3558-bd83-4394-b858-0b82b4be966c
-- title:
--   Cons: ka Wt n
-- statement:
--   The Cons construction uses the ka Wt n property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/AbelianOpenPart/KaSmallNonpos.lean#L297-L299
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/AbelianOpenPart/KaSmallNonpos.lean#L297-L299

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

theorem Formalism.MainNotions.DIV.Cons.kaWt_n (D : D7) (hK : DV.KapDef D) (hn : Even D.R.nV) (j : ℕ) : (kaWt D hK hn j).n = D.R.nV := by sorry
