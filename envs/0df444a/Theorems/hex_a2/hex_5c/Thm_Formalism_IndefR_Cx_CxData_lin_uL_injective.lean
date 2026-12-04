-- Prove2me | Theorems.hex_a2.hex_5c.Thm_Formalism_IndefR_Cx_CxData_lin_uL_injective
-- name    : Formalism.IndefR.Cx.CxData.lin_uL_injective
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T11:25:22.021156+00:00
-- url     : https://prove2.me/theorems/a25cf4fc-fa64-5bbc-a8e0-7013ccf884b5
-- title:
--   Cx Data: lin u L injective
-- statement:
--   The Cx Data construction uses the lin u L injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/EqZeroOfRangeAdjoint.lean#L57-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/EqZeroOfRangeAdjoint.lean#L57-L62

import Mathlib
import Definitions.hex_33.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_CutTuples2
import Definitions.hex_8b.hex_fd.Def_Formalism_LocalToGlobal_IndefiniteReal_CxLemmas
import Definitions.hex_89.hex_5d.Def_Formalism_LocalToGlobal_IndefiniteReal_EqZeroOfRangeAdjoint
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
open Formalism.IndefR.Cx.CxData
variable {Bs : DefBase K} {A : DefAmb Bs} (X : CxData A) {fc : DefSub A → DefFace Bs} (cr : Crd A fc) (b : Bool)

theorem Formalism.IndefR.Cx.CxData.lin_uL_injective (hW : (lv (fc X.zs) b).WF) (hn : 0 < X.nP b) (hI : X.IsoL cr b) (j : Bs.J) (t : Bs.Tup) :
    Function.Injective (lin (X.uL cr b j t)) := by sorry
