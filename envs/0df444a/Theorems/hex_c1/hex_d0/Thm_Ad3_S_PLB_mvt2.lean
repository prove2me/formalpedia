-- Prove2me | Theorems.hex_c1.hex_d0.Thm_Ad3_S_PLB_mvt2
-- name    : Ad3.S.PLB.mvt2
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:01:15.084652+00:00
-- url     : https://prove2.me/theorems/c1d002b5-08a5-518e-9095-d3b8b4317253
-- title:
--   PLB: mvt2
-- statement:
--   The PLB construction uses the mvt2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/StripEstimates/SecondDifferenceCpowBound.lean#L29-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/StripEstimates/SecondDifferenceCpowBound.lean#L29-L41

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

theorem Ad3.S.PLB.mvt2 {h h' h'' : ℝ → ℂ} {K : ℝ}
    (d1 : ∀ t ∈ Set.Icc (0:ℝ) 1, HasDerivAt h (h' t) t)
    (d2 : ∀ t ∈ Set.Icc (0:ℝ) 1, HasDerivAt h' (h'' t) t)
    (h0 : h' 0 = 0) (hK : ∀ t ∈ Set.Icc (0:ℝ) 1, ‖h'' t‖ ≤ K) : ‖h 1 - h 0‖ ≤ K := by sorry
