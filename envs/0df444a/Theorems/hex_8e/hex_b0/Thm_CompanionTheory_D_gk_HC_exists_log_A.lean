-- Prove2me | Theorems.hex_8e.hex_b0.Thm_CompanionTheory_D_gk_HC_exists_log_A
-- name    : CompanionTheory.D.gk.HC.exists_log_A
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T16:41:59.71292+00:00
-- url     : https://prove2.me/theorems/8eb02243-f34c-52ae-af90-f1140868523a
-- title:
--   HC: exists log A
-- statement:
--   The HC construction uses the exists log A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/AnalyticIntertwiners/CommutatorAdjointHolds.lean#L170-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/AnalyticIntertwiners/CommutatorAdjointHolds.lean#L170-L205

import Definitions.hex_98.hex_13.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_NilpotentOfPowerTraces
import Definitions.hex_81.hex_09.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_CommutatorAdjointHolds
import Theorems.hex_d4.hex_f0.Thm_CompanionTheory_LimBd_URep_UnitaryRep_IsEquivalent_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Topology Filter
open scoped InnerProductSpace NNReal ENNReal
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.HC
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool}
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

theorem CompanionTheory.D.gk.HC.exists_log_A (n : ℕ) : ∃ L : (Fin n → Fin n → ℂ) → (Fin n → Fin n → ℂ),
    AnalyticAt ℝ L (Matrix.of.symm 1) ∧ L (Matrix.of.symm 1) = 0 ∧
    (∀ᶠ z in 𝓝 (Matrix.of.symm (1 : Matrix (Fin n) (Fin n) ℂ)), NormedSpace.exp (Matrix.of (L z)) = Matrix.of z) ∧
    ∀ᶠ Y in 𝓝 (0 : Fin n → Fin n → ℂ), L (Matrix.of.symm (NormedSpace.exp (Matrix.of Y))) = Y := by sorry
