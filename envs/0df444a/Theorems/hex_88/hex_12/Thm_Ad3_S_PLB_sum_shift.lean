-- Prove2me | Theorems.hex_88.hex_12.Thm_Ad3_S_PLB_sum_shift
-- name    : Ad3.S.PLB.sum_shift
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:01:19.804117+00:00
-- url     : https://prove2.me/theorems/8812ac75-0179-53fc-a3d8-f55ead523a33
-- title:
--   PLB: sum shift
-- statement:
--   The PLB construction uses the sum shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/StripEstimates/SecondDifferenceCpowBound.lean#L244-L258
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/StripEstimates/SecondDifferenceCpowBound.lean#L244-L258

import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_be.hex_0c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_SecondDifferenceCpowBound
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
open Ad3.S.PLB

theorem Ad3.S.PLB.sum_shift (q : ℕ) (f : ℕ → ℂ) (hper : ∀ n, f (n + q) = f n) (n : ℕ) :
    ∑ j ∈ Finset.range q, f (n + j + 1) = ∑ j ∈ Finset.range q, f (j + 1) := by sorry
