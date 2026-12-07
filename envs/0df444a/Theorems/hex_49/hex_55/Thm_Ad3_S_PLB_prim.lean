-- Prove2me | Theorems.hex_49.hex_55.Thm_Ad3_S_PLB_prim
-- name    : Ad3.S.PLB.prim
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:01:09.025308+00:00
-- url     : https://prove2.me/theorems/495512ac-489a-544e-83c0-4bb3e97601d5
-- title:
--   PLB: prim
-- statement:
--   The PLB construction uses the prim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/StripEstimates/SecondDifferenceCpowBound.lean#L260-L306
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/StripEstimates/SecondDifferenceCpowBound.lean#L260-L306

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

theorem Ad3.S.PLB.prim (q : ℕ) (hq : 0 < q) (f : ℕ → ℂ) (B : ℝ) (hper : ∀ n, f (n + q) = f n) (hb : ∀ n, ‖f n‖ ≤ B) :
    ∃ (m : ℂ) (P : ℕ → ℂ), ‖m‖ ≤ B ∧ P 0 = 0 ∧ (∀ n, P (n + 1) = P n + (f (n + 1) - m)) ∧
      (∀ n, P (n + q) = P n) ∧ ∀ n, ‖P n‖ ≤ 2 * B * q := by sorry
