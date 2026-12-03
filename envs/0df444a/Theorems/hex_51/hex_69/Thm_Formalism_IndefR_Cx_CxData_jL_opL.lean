-- Prove2me | Theorems.hex_51.hex_69.Thm_Formalism_IndefR_Cx_CxData_jL_opL
-- name    : Formalism.IndefR.Cx.CxData.jL_opL
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T08:01:33.492267+00:00
-- url     : https://prove2.me/theorems/5169902f-c5ae-5f72-8a5e-cd33f9357d01
-- title:
--   Cx Data: j L op L
-- statement:
--   The Cx Data construction uses the j L op L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/MemRangeAdjointOfKerStable.lean#L49-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/MemRangeAdjointOfKerStable.lean#L49-L53

import Mathlib
import Definitions.hex_33.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_CutTuples2
import Definitions.hex_f5.hex_93.Def_Formalism_LocalToGlobal_IndefiniteReal_MemRangeAdjointOfKerStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module
open scoped InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Cx
open Formalism.L2.Indef
variable {K : Type} [Field K] [NumberField K] [StarRing K]
open Formalism.IndefR.Cx.CxData
variable {Bs : DefBase K} {A : DefAmb Bs} (X : CxData A)

theorem Formalism.IndefR.Cx.CxData.jL_opL (hL : X.KFormL) (j : Bs.J) (t : Bs.Tup) (i : A.OpL j t) (x : A.FL j t) :
    X.jL j t (A.opL j t i x) = X.opLC j t i (X.jL j t x) := by sorry
