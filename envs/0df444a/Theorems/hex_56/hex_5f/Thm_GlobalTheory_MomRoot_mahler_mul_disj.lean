-- Prove2me | Theorems.hex_56.hex_5f.Thm_GlobalTheory_MomRoot_mahler_mul_disj
-- name    : GlobalTheory.MomRoot.mahler_mul_disj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:27:10.08812+00:00
-- url     : https://prove2.me/theorems/565f3dd9-72d2-5881-9d47-88b6f85a133e
-- title:
--   Mom Root: mahler mul disj
-- statement:
--   The Mom Root construction uses the mahler mul disj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LatticeJetsAreBoundedMomentsOfTensorFourthPower.lean#L33-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LatticeJetsAreBoundedMomentsOfTensorFourthPower.lean#L33-L40

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_5a.hex_21.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_IsSemiChar
import Definitions.hex_9f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MahlerCoefficientNormLeOneIffJetsBoundedMeasureMStatement
import Definitions.hex_e0.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MahlerJetCoefficientMulStatement
import Definitions.hex_2c.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MahlerJetCoefficientOfFamilyZeroOffEmbeddingStatement
import Definitions.hex_f5.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MahlerJetCoefficientMulOfDisjointSupportStatement
import Definitions.hex_45.hex_86.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LatticeJetsAreBoundedMomentsOfTensorFourthPower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.MomN Formalism.L2.Th1.H
noncomputable section
open GlobalTheory GlobalTheory.MomRoot

theorem GlobalTheory.MomRoot.mahler_mul_disj (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] (ι' : Type) [Fintype ι'] [DecidableEq ι']
    (u : ι' → V) (F H : V → ℂ) (hF : ContDiff ℂ ⊤ F) (hH : ContDiff ℂ ⊤ H) (S T : Finset ι') (hST : Disjoint S T)
    (hFS : ∀ k : ι' → ℕ, (∃ p, p ∉ S ∧ k p ≠ 0) → mahler u F k = 0)
    (hHT : ∀ k : ι' → ℕ, (∃ p, p ∉ T ∧ k p ≠ 0) → mahler u H k = 0) :
    (∀ N : ι' → ℕ, (∃ p, p ∉ S ∪ T ∧ N p ≠ 0) → mahler u (fun z => F z * H z) N = 0) ∧
    (∀ N : ι' → ℕ, (∀ p, p ∉ S ∪ T → N p = 0) → mahler u (fun z => F z * H z) N =
      mahler u F (fun p => if p ∈ S then N p else 0) * mahler u H (fun p => if p ∈ T then N p else 0)) := by sorry
