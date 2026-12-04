-- Prove2me | Theorems.hex_bb.hex_de.Thm_Formalism_IndefR_Fin_idemSum_of_noConj
-- name    : Formalism.IndefR.Fin.idemSum_of_noConj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:27:07.232093+00:00
-- url     : https://prove2.me/theorems/bbde52a4-5e90-5c5f-95cd-770c22f9b634
-- title:
--   Fin: idem Sum of no Conj
-- statement:
--   The Fin construction uses the idem Sum of no Conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/IdemSumOfNoConj.lean#L16-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/IdemSumOfNoConj.lean#L16-L32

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
open Classical

theorem Formalism.IndefR.Fin.idemSum_of_noConj (S : Finset (Formalism.L2.DIV.Pl D.host.E))
    (hnc : ∀ P ∈ S, ∀ P' ∈ S, ¬ Lev.IsConjPl (D := D) P P') :
    ∃ e : AE D, Formalism.IndefR.Datum.IsIdemSum e S := by sorry
