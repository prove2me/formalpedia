-- Prove2me | Theorems.hex_4b.hex_c1.Thm_CompanionTheory_D_gk_HC_exists_logG_A
-- name    : CompanionTheory.D.gk.HC.exists_logG_A
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T16:42:08.211925+00:00
-- url     : https://prove2.me/theorems/4bc11628-1a6a-51ba-84f5-59906339e431
-- title:
--   HC: exists log G A
-- statement:
--   The HC construction uses the exists log G A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/AnalyticIntertwiners/CommutatorAdjointHolds.lean#L232-L269
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/AnalyticIntertwiners/CommutatorAdjointHolds.lean#L232-L269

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

theorem CompanionTheory.D.gk.HC.exists_logG_A (ε : Fin n → Bool) : ∃ L : (Fin n → Fin n → ℂ) → (Fin n → Fin n → ℂ),
    AnalyticAt ℝ L (Matrix.of.symm 1) ∧ L (Matrix.of.symm 1) = 0 ∧
    ∀ᶠ z in 𝓝 (Matrix.of.symm (1 : Matrix (Fin n) (Fin n) ℂ)), NormedSpace.exp (Matrix.of (L z)) = Matrix.of z ∧
      (Matrix.of z ∈ Formalism.MainNotions.S.UJset ε → inG ε (Matrix.of (L z))) := by sorry
