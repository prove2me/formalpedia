-- Prove2me | Theorems.hex_66.hex_d6.Thm_GlobalTheory_OddFrame_tendsto_inv_qParam_pow_mul
-- name    : GlobalTheory.OddFrame.tendsto_inv_qParam_pow_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:10:31.728973+00:00
-- url     : https://prove2.me/theorems/66d6b348-01bb-48a8-b8aa-87b6034a5c62
-- title:
--   Odd Frame: tendsto inv q Param pow mul
-- statement:
--   The Odd Frame construction uses the tendsto inv q Param pow mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsTendstoSlashEvaluationMatrixMul.lean#L15-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsTendstoSlashEvaluationMatrixMul.lean#L15-L33

import Mathlib
import Definitions.hex_a4.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexOfGammaLe
import Definitions.hex_d3.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlashQExpansionCoeffWidthTransformStatement
import Definitions.hex_a1.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoeffEqZeroOfSumPlusMinusRepsEqZeroStatement
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlashSubQExpansionPartialSumIsBigOStatement
import Definitions.hex_3a.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTendstoSlashEvaluationMatrixMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperHalfPlane Filter GlobalTheory.OddFrame
open ModularForm (E₄ E₆)
open scoped MatrixGroups ModularForm Manifold Topology
open GlobalTheory GlobalTheory.OddFrame

theorem GlobalTheory.OddFrame.tendsto_inv_qParam_pow_mul {M a : ℕ} (ha : a < M) {g : ℍ → ℂ}
    (hg : g =O[atImInfty] fun τ : ℍ => Real.exp (-2 * Real.pi * τ.im)) :
    Tendsto (fun τ : ℍ => (Function.Periodic.qParam (M : ℝ) (τ : ℂ) ^ a)⁻¹ * g τ) atImInfty (𝓝 0) := by sorry
