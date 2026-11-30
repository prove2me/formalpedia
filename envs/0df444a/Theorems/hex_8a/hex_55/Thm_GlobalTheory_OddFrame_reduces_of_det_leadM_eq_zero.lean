-- Prove2me | Theorems.hex_8a.hex_55.Thm_GlobalTheory_OddFrame_reduces_of_det_leadM_eq_zero
-- name    : GlobalTheory.OddFrame.reduces_of_det_leadM_eq_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:18:29.0603+00:00
-- url     : https://prove2.me/theorems/8a5532f5-5fe5-4456-a980-bc9dc25b0765
-- title:
--   Odd Frame: reduces of det lead M eq zero
-- statement:
--   The Odd Frame construction uses the reduces of det lead M eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ReducesToSmallerOddWeightOfLeadingCoeffMatrixDet.lean#L28-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ReducesToSmallerOddWeightOfLeadingCoeffMatrixDet.lean#L28-L116

import Mathlib
import Definitions.hex_a4.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexOfGammaLe
import Definitions.hex_d3.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlashQExpansionCoeffWidthTransformStatement
import Definitions.hex_a1.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoeffEqZeroOfSumPlusMinusRepsEqZeroStatement
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlashSubQExpansionPartialSumIsBigOStatement
import Definitions.hex_a1.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLevelOneFormOneAddExpDecayStatement
import Definitions.hex_9a.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsEqDiscriminantMulOfExpDecayCuspsStatement
import Definitions.hex_06.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ReducesToSmallerOddWeightOfLeadingCoeffMatrixDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane Filter GlobalTheory.OddFrame Asymptotics
open ModularForm (E₄ E₆)
open scoped MatrixGroups ModularForm Manifold Topology
open GlobalTheory GlobalTheory.OddFrame

theorem GlobalTheory.OddFrame.reduces_of_det_leadM_eq_zero : ∀ (M : ℕ) (Γ : Subgroup SL(2, ℤ)) (r : ℕ) (s : Fin r → SL(2, ℤ))
    (w : Fin r → ℤ) (F : Fin r → ℍ → ℂ), 0 < M → CongruenceSubgroup.Gamma M ≤ Γ → IsReps Γ s →
    (∀ j, Odd (w j) ∧ IsMF Γ (w j) (F j)) → (leadM M s w F).det = 0 → Reduces Γ w F := by sorry
