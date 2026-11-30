-- Prove2me | Theorems.hex_49.hex_90.Thm_GlobalTheory_JointHarm_BlockWeights_row_col_weights_agree
-- name    : GlobalTheory.JointHarm.BlockWeights.row_col_weights_agree
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:51:50.702968+00:00
-- url     : https://prove2.me/theorems/49901a3d-1924-4a80-9611-19e82eeb0770
-- title:
--   Block Weights: row col weights agree
-- statement:
--   The Block Weights construction uses the row col weights agree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RowColWeightsAgree.lean#L98-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RowColWeightsAgree.lean#L98-L140

import Mathlib
import Definitions.hex_f8.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ISupEigenspaceEqTop
import Definitions.hex_0b.hex_16.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_RowAddGenericRowAddTerm
import Definitions.hex_5d.hex_32.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ColumnDegreeLe
import Definitions.hex_e5.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RowColWeightsAgree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.Capelli Formalism.BasicNotions.TH GlobalTheory.JointHarm
open GlobalTheory GlobalTheory.JointHarm GlobalTheory.JointHarm.BlockWeights

theorem GlobalTheory.JointHarm.BlockWeights.row_col_weights_agree : ∀ (σ : Type) [DecidableEq σ] (p r : ℕ) (z : Fin p × Fin r → σ), Function.Injective z → ∀ (P : MvPolynomial σ ℂ) (a : Fin p → ℕ) (a' : Fin r → ℕ), P ≠ 0 → Antitone a → (∀ i j : Fin p, i < j → rowOp ℂ z i j P = 0) → (∀ i j : Fin r, i < j → colOp ℂ z i j P = 0) → (∀ i, rowOp ℂ z i i P = (a i : ℂ) • P) → (∀ i, colOp ℂ z i i P = (a' i : ℂ) • P) → ∃ α : ℕ → ℕ, Antitone α ∧ (∀ i, min p r ≤ i → α i = 0) ∧ (∀ i : Fin p, a i = α i) ∧ ∀ i : Fin r, a' i = α i := by sorry
