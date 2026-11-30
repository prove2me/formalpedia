-- Prove2me | Theorems.hex_9b.hex_a8.Thm_CompanionTheory_D_gk_HC_compact_sq_le_A
-- name    : CompanionTheory.D.gk.HC.compact_sq_le_A
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T16:42:08.553007+00:00
-- url     : https://prove2.me/theorems/9ba8cfb5-34a2-5c90-9d62-a08baf341069
-- title:
--   HC: compact sq le A
-- statement:
--   The HC construction uses the compact sq le A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/AnalyticIntertwiners/CommutatorAdjointHolds.lean#L18-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/AnalyticIntertwiners/CommutatorAdjointHolds.lean#L18-L35

import Definitions.hex_98.hex_13.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_NilpotentOfPowerTraces
import Definitions.hex_81.hex_09.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_CommutatorAdjointHolds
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
variable {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M] {E : Fin n → Fin n → Module.End ℂ M}

theorem CompanionTheory.D.gk.HC.compact_sq_le_A (hU : IsInfUnitary ε E) (x : M) {a b : Fin n} (hab : ε a = ε b) :
    ‖E a b x‖ ^ 2 ≤ RCLike.re (inner ℂ (casimirK ε E x) x) := by sorry
