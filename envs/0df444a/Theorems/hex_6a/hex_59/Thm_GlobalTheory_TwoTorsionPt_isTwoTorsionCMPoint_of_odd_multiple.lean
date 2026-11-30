-- Prove2me | Theorems.hex_6a.hex_59.Thm_GlobalTheory_TwoTorsionPt_isTwoTorsionCMPoint_of_odd_multiple
-- name    : GlobalTheory.TwoTorsionPt.isTwoTorsionCMPoint_of_odd_multiple
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:43:10.858522+00:00
-- url     : https://prove2.me/theorems/6a59cfb5-ba76-54e9-960b-b15af9e12e75
-- title:
--   Two Torsion Pt: is Two Torsion CMPoint of odd multiple
-- statement:
--   The Two Torsion Pt construction uses the is Two Torsion CMPoint of odd multiple property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsTwoTorsionCMPointAllConjugates.lean#L30-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsTwoTorsionCMPointAllConjugates.lean#L30-L55

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_fa.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaComplexConjugationCompatibleStatement
import Definitions.hex_67.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ConjugateCurveDatumLatticeIsCurveLatticeStatement
import Definitions.hex_7d.hex_10.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutesStatement
import Definitions.hex_1b.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatumStatement
import Definitions.hex_a7.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTwoTorsionCMPointAllConjugates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open GlobalTheory GlobalTheory.TwoTorsionPt

theorem GlobalTheory.TwoTorsionPt.isTwoTorsionCMPoint_of_odd_multiple (D : D7) (Λ : AddSubgroup ℂ) {δ : ℂ} (hδ : δ ≠ 0) {N : ℕ} (hN : Odd N)
    (hmem : δ * N ∈ Λ) (hint : ∀ w ∈ Λ, ∃ x : ℂ, IsIntegral ℤ x ∧ w = δ * x) :
    GL3Theta.IsTwoTorsionPointUnkilled D Λ (δ * N / 2) := by sorry
