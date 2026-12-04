-- Prove2me | Theorems.hex_b2.hex_e2.Thm_Formalism_IndefR_Cx_CxData_theta_jL_inj
-- name    : Formalism.IndefR.Cx.CxData.theta_jL_inj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T11:14:50.660411+00:00
-- url     : https://prove2.me/theorems/b2e211de-df5e-532b-85c7-a9b9441a56ee
-- title:
--   Cx Data: theta j L inj
-- statement:
--   The Cx Data construction uses the theta j L inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/EigSumLeComapSemi.lean#L122-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/EigSumLeComapSemi.lean#L122-L128

import Mathlib
import Definitions.hex_75.hex_dd.Def_Formalism_LocalToGlobal_IndefiniteReal_CxToPkgFamIn
import Definitions.hex_f5.hex_93.Def_Formalism_LocalToGlobal_IndefiniteReal_MemRangeAdjointOfKerStable
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_cb.hex_fd.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MapPowSub
import Definitions.hex_7a.hex_e8.Def_Formalism_LocalToGlobal_IndefiniteReal_EigSumLeComapSemi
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
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.L2.Col
variable {K : Type} [Field K] [NumberField K] [StarRing K]
open Formalism.IndefR.Cx.CxData
variable {Bs : DefBase K} {A : DefAmb Bs} (X : CxData A)

theorem Formalism.IndefR.Cx.CxData.theta_jL_inj (hL : X.KFormL) (j : Bs.J) (t : Bs.Tup) (z : A.FL j t) (hz : z ∈ X.Zl j t)
    (h0 : X.θ' j t (X.jL j t z) = 0) : z = 0 := by sorry
