-- Prove2me | Theorems.hex_d9.hex_67.Thm_Formalism_IndefR_Cx_finrank_iSup_eq_sum
-- name    : Formalism.IndefR.Cx.finrank_iSup_eq_sum
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T08:25:28.808482+00:00
-- url     : https://prove2.me/theorems/d967d5cd-6a22-5fae-a375-df222b4370d1
-- title:
--   Cx: finrank i Sup eq sum
-- statement:
--   The Cx construction uses the finrank i Sup eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinrankISupLeSum.lean#L80-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinrankISupLeSum.lean#L80-L95

import Mathlib
import Definitions.hex_92.hex_c5.Def_Formalism_LocalToGlobal_IndefiniteReal_PartsOrth
import Definitions.hex_33.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_CutTuples2
import Definitions.hex_8b.hex_fd.Def_Formalism_LocalToGlobal_IndefiniteReal_CxLemmas
import Definitions.hex_ea.hex_29.Def_Formalism_LocalToGlobal_IndefiniteReal_FinrankISupLeSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Cx
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {R V : Type} [Field R] [AddCommGroup V] [Module R V] [FiniteDimensional R V]

theorem Formalism.IndefR.Cx.finrank_iSup_eq_sum {ι : Type} [Fintype ι] (S : ι → Submodule R V) (hS : iSupIndep S) :
    finrank R (⨆ i, S i : Submodule R V) = ∑ i, finrank R (S i) := by sorry
