-- Prove2me | Theorems.hex_63.hex_5e.Thm_Ad3_S_ScalarIntegralEstimates_cpow_ne
-- name    : Ad3.S.ScalarIntegralEstimates.cpow_ne
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:01:43.717219+00:00
-- url     : https://prove2.me/theorems/635e1fe5-a9cf-5028-86bc-87733e9b4ea8
-- title:
--   Scalar Integral Estimates: cpow ne
-- statement:
--   The Scalar Integral Estimates construction uses the cpow ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/StripEstimates/ScalarIntegralEstimates.lean#L37-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/StripEstimates/ScalarIntegralEstimates.lean#L37-L38

import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_9a.hex_e9.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_ScalarIntegralEstimates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperHalfPlane hiding I
open MeasureTheory Complex CongruenceSubgroup Filter Topology NumberField IsDedekindDomain
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementSection (localChar)
open scoped MatrixGroups ModularForm Modular ComplexConjugate Real ArithmeticFunction.Moebius NumberTheorySymbols
open Ad3 Ad3.S
open Ad3.S.ScalarIntegralEstimates

theorem Ad3.S.ScalarIntegralEstimates.cpow_ne (x y : ℂ) (hx : x ≠ 0) : x ^ y ≠ 0 := by sorry
