-- Prove2me | Theorems.hex_be.hex_a1.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_EeJ_famOf
-- name    : Formalism.L2.GlobalTheoryTheory.FamRec.EeJ_famOf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:10:10.008115+00:00
-- url     : https://prove2.me/theorems/bea1d915-b08d-5fdc-8ecf-40691df234f2
-- title:
--   Fam Rec: Ee J fam Of
-- statement:
--   The Fam Rec construction uses the Ee J fam Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L971-L977
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L971-L977

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.HN Formalism.LFunctionChainParameters
variable {D : D7} (L : SizeData₂ D)
variable (m : ℕ) (A : Mx D)

theorem Formalism.L2.GlobalTheoryTheory.FamRec.EeJ_famOf (u : D.what₂.Word) (j : Fin m) :
    (famOf L m A).EeJ u j = ∑ w ∈ L.supp, SizeData₂.sz w (L.E u (j.val + 1) w) := by sorry
