-- Prove2me | Theorems.hex_bb.hex_af.Thm_Formalism_IndefR_Cx_CxData_gram_uL
-- name    : Formalism.IndefR.Cx.CxData.gram_uL
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T11:25:01.852244+00:00
-- url     : https://prove2.me/theorems/bbaf787e-d4c9-5dc1-a58a-f3d02fb79cc9
-- title:
--   Cx Data: gram u L
-- statement:
--   The Cx Data construction uses the gram u L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/EqZeroOfRangeAdjoint.lean#L48-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/EqZeroOfRangeAdjoint.lean#L48-L55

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

theorem Formalism.IndefR.Cx.CxData.gram_uL (hI : X.IsoL cr b) (j : Bs.J) (t : Bs.Tup) :
    Matrix.gram ℂ (X.uL cr b j t) = ((X.nP b : ℝ) : ℂ) • metOf ((lv (fc X.zs) b).XT j t Bs.v0) := by sorry
