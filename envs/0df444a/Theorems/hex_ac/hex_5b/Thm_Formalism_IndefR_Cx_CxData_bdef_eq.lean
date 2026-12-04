-- Prove2me | Theorems.hex_ac.hex_5b.Thm_Formalism_IndefR_Cx_CxData_bdef_eq
-- name    : Formalism.IndefR.Cx.CxData.bdef_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T09:04:38.718321+00:00
-- url     : https://prove2.me/theorems/ac5bbc43-e989-5d3e-8bb2-18a4008e64a5
-- title:
--   Cx Data: bdef eq
-- statement:
--   The Cx Data construction uses the bdef eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/IsometricPeriodsOfHypotheses.lean#L161-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/IsometricPeriodsOfHypotheses.lean#L161-L174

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
variable {eV : ∀ t, (Fin ((fc X.zs).Df1.nV t) → K) →ₗ[K] A.FR t} {sEE : X.EE →ₗ⋆[ℂ] (fc X.zs).Sp.HH} {d : X.MIDat fc}

theorem Formalism.IndefR.Cx.CxData.bdef_eq (hW : (fc X.zs).Df1.WF) (hJ : X.JIsoR cv) (hRL : X.RatLev cr cv true) (hDn : X.DnLev cv true)
    (hUp : X.UpLev cv true) (hC : X.CoordinatesInGoodPart cr cv true) (hE : X.EVTie cr cv eV) (hU : X.MIUnit d)
    (hI : X.MIid eV sEE d) (u : (fc X.zs).Dc.Mem) (φ : Fin ((fc X.zs).Dc.a u) → K)
    (y : Fin ((lv (fc X.zs) true).dQ Bs.μ0) → K) :
    Bs.v0.embedding (X.Bdef u φ y) =
      d.a u * ⟪sEE (d.V (X.iC cr true Bs.μ0 (cpt Bs.v0.embedding y))),
        (fc X.zs).Sp.Pu u ((d.U u).mulVec (cpt Bs.v0.embedding φ))⟫_ℂ := by sorry
