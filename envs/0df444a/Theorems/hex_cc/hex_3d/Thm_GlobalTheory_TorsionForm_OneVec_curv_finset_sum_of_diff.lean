-- Prove2me | Theorems.hex_cc.hex_3d.Thm_GlobalTheory_TorsionForm_OneVec_curv_finset_sum_of_diff
-- name    : GlobalTheory.TorsionForm.OneVec.curv_finset_sum_of_diff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:10:03.872198+00:00
-- url     : https://prove2.me/theorems/cc3d262d-d2a8-5d6b-a588-f61503c4c17a
-- title:
--   One Vec: curv finset sum of diff
-- statement:
--   The One Vec construction uses the curv finset sum of diff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CurvFinsetSumOfDiff.lean#L38-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CurvFinsetSumOfDiff.lean#L38-L50

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_98.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullFullL
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_c2.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvFinsetSumOfDiff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.OneVec
open scoped Real ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.OneVec
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}

theorem GlobalTheory.TorsionForm.OneVec.curv_finset_sum_of_diff (τ : E → Matrix (Fin g) (Fin g) ℂ) (h : Pt E g → ℝ) (β : Fin n → E)
    (b : E) (u : ℝ) {ι : Type} (s : Finset ι) (G : ι → (Fin g → ℂ) → Ext (n + n + g))
    (hG : ∀ i, Differentiable ℝ (G i)) (z : Fin g → ℂ)
    (hd : ∀ i ∈ s, DifferentiableAt ℝ (superconn τ h β u fun P : Pt E g => G i P.2) (b, z)) :
    curv τ h β b u (fun y => ∑ i ∈ s, G i y) z = ∑ i ∈ s, curv τ h β b u (G i) z := by sorry
