-- Prove2me | Theorems.hex_bb.hex_e5.Thm_Formalism_L2_DIV_plConj_vAdd
-- name    : Formalism.L2.DIV.plConj_vAdd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T08:32:09.450021+00:00
-- url     : https://prove2.me/theorems/bbe56d67-d997-5687-bfdf-ee3777a0f8b9
-- title:
--   DIV: pl Conj v Add
-- statement:
--   The DIV construction uses the pl Conj v Add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/TiedLemmas.lean#L19-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/TiedLemmas.lean#L19-L26

import Mathlib
import Definitions.hex_e2.hex_62.Def_Formalism_LocalToGlobal_Divisibility_RowSideTie
import Definitions.hex_28.hex_2a.Def_Formalism_LocalToGlobal_Divisibility_TiedLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.L2.Indef
open Formalism.BasicNotions

theorem Formalism.L2.DIV.plConj_vAdd (D : D7) (w : D.what₂.places.Pl) (x : D.what₂.LL) :
    vAdd (D.plEq (D.what₂.places.conj w)) x = vAdd (D.plEq w) (star x) := by sorry
