-- Prove2me | Theorems.hex_88.hex_53.Thm_P2M_Formalism_IndefR_Cx_cpt_zero__1682dcb6d1ba
-- name    : P2M_Formalism_IndefR_Cx_cpt_zero__1682dcb6d1ba
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T10:01:02.033834+00:00
-- url     : https://prove2.me/theorems/8853062e-051f-5d12-9386-94338520198e
-- title:
--   P2 M Formalism Indef R Cx cpt zero  1682dcb6d1ba: P2 M Formalism Indef R Cx cpt zero  1682dcb6d1ba
-- statement:
--   The P2 M Formalism Indef R Cx cpt zero  1682dcb6d1ba construction uses the P2 M Formalism Indef R Cx cpt zero  1682dcb6d1ba property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/IsometricPeriodsOfHypotheses.lean#L48-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/IsometricPeriodsOfHypotheses.lean#L48-L50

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

theorem P2M_Formalism_IndefR_Cx_cpt_zero__1682dcb6d1ba (σ : K →+* ℂ) (n : ℕ) : cpt σ (0 : Fin n → K) = 0 := by sorry

alias «Formalism».«IndefR».«Cx».«cpt_zero'» := P2M_Formalism_IndefR_Cx_cpt_zero__1682dcb6d1ba
