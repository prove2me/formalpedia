-- Prove2me | Theorems.hex_c0.hex_cd.Thm_Formalism_IndefR_Fin_g_mem_of_div
-- name    : Formalism.IndefR.Fin.g_mem_of_div
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T21:03:56.541886+00:00
-- url     : https://prove2.me/theorems/c0cd0f60-64c5-5024-abd8-3a7b3684e855
-- title:
--   Fin: g mem of div
-- statement:
--   The Fin construction uses the g mem of div property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/IdemSumOfNoConj.lean#L34-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/IdemSumOfNoConj.lean#L34-L39

import Definitions.hex_1a.hex_5f.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksExist
import Definitions.hex_05.hex_22.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemOrth
import Definitions.hex_01.hex_dc.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemSumOfNoConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions IsDedekindDomain NumberField Formalism.L2.Theta
open Formalism Formalism.IndefR Formalism.IndefR.Fin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.IndefR.Fin.g_mem_of_div (C : Formalism.L2.Host.CharFrame D) {k : Fin 2} {PP : Formalism.L2.DIV.Pl D.host.E} (h : C.P.Div k PP) :
    ((D.host.g k : ℕ) : 𝓞 D.host.E) ∈ PP.asIdeal := by sorry
