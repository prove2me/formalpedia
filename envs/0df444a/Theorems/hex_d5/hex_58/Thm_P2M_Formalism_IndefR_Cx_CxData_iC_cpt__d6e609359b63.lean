-- Prove2me | Theorems.hex_d5.hex_58.Thm_P2M_Formalism_IndefR_Cx_CxData_iC_cpt__d6e609359b63
-- name    : P2M_Formalism_IndefR_Cx_CxData_iC_cpt__d6e609359b63
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T08:27:35.946485+00:00
-- url     : https://prove2.me/theorems/d558597e-3d9b-5af0-9317-1c0ec011cfd6
-- title:
--   P2 M Formalism Indef R Cx Cx Data i C cpt  d6e609359b63: P2 M Formalism Indef R Cx Cx Data i C cpt  d6e609359b63
-- statement:
--   The P2 M Formalism Indef R Cx Cx Data i C cpt  d6e609359b63 construction uses the P2 M Formalism Indef R Cx Cx Data i C cpt  d6e609359b63 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/IsometricPeriodsOfHypotheses.lean#L121-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/IsometricPeriodsOfHypotheses.lean#L121-L127

import Mathlib
import Definitions.hex_33.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_CutTuples2
import Definitions.hex_8b.hex_fd.Def_Formalism_LocalToGlobal_IndefiniteReal_CxLemmas
import Definitions.hex_83.hex_ce.Def_Formalism_LocalToGlobal_IndefiniteReal_CutPassage
import Definitions.hex_25.hex_fe.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ValBasic
import Definitions.hex_14.hex_4d.Def_Formalism_LocalToGlobal_IndefiniteReal_IsometricPeriodsOfHypotheses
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
variable {Bs : DefBase K} {A : DefAmb Bs} (X : CxData A)
variable {fc : DefSub A → DefFace Bs} (cr : Crd A fc) (cv : CrdV A)

theorem P2M_Formalism_IndefR_Cx_CxData_iC_cpt__d6e609359b63 (b : Bool) (t : Bs.Tup) (x : Fin ((lv (fc X.zs) b).dQ t) → K) :
    X.iC cr b t (cpt Bs.v0.embedding x) = X.Θ t (X.jR t (cr.toR X.zs b t x)) := by sorry

alias «Formalism».«IndefR».«Cx».«CxData».«iC_cpt'» := P2M_Formalism_IndefR_Cx_CxData_iC_cpt__d6e609359b63
