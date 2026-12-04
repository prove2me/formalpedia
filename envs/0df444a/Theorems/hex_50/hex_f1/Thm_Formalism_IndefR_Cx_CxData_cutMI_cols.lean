-- Prove2me | Theorems.hex_50.hex_f1.Thm_Formalism_IndefR_Cx_CxData_cutMI_cols
-- name    : Formalism.IndefR.Cx.CxData.cutMI_cols
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T10:00:19.783235+00:00
-- url     : https://prove2.me/theorems/50f1e019-2cd8-5306-ac6d-bb2239266d96
-- title:
--   Cx Data: cut MI cols
-- statement:
--   The Cx Data construction uses the cut MI cols property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/IsometricPeriodsOfHypotheses.lean#L334-L341
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/IsometricPeriodsOfHypotheses.lean#L334-L341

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

theorem Formalism.IndefR.Cx.CxData.cutMI_cols (eV : ∀ t, (Fin ((fc X.zs).Df1.nV t) → K) →ₗ[K] A.FR t) (sEE : X.EE →ₗ⋆[ℂ] (fc X.zs).Sp.HH)
    (hW : (fc X.zs).Df1.WF) (hpos : X.H4pos) (h2 : X.H2 cr true) (hr : X.RATmu cr true) (hJ : X.JIsoR cv)
    (hRL : X.RatLev cr cv true) (hDn : X.DnLev cv true) (hUp : X.UpLev cv true) (hC : X.CoordinatesInGoodPart cr cv true)
    (hE : X.EVTie cr cv eV) (hS : X.SEEIso sEE) (hM : X.MIstar eV sEE) :
    ∃ ζ : (fc X.zs).Dc.Mem → Bs.Tup → K, (X.colOf cr (X.colDef (fun u t => (ζ u t)⁻¹) sEE)).PairingFactorsThroughPeriods ∧
      (X.colOf cr (X.colDef (fun u t => (ζ u t)⁻¹) sEE)).L1e := by sorry
