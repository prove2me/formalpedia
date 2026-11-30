-- Prove2me | Theorems.hex_b5.hex_ea.Thm_PositivityTheory_KB_ChainCochainPairing_evh_eq_sum
-- name    : PositivityTheory.KB.ChainCochainPairing.evh_eq_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T15:58:57.392329+00:00
-- url     : https://prove2.me/theorems/b5ea7ed2-b394-5c52-b81d-222491ae6fe4
-- title:
--   Chain Cochain Pairing: evh eq sum
-- statement:
--   The Chain Cochain Pairing construction uses the evh eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/EvaluationSums/EvhEqSum.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/EvaluationSums/EvhEqSum.lean#L17-L19

import Definitions.hex_85.hex_6e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ActLPos
import Definitions.hex_45.hex_01.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_EvaluationSums_SuccAboveSuccEqCons
import Definitions.hex_27.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_EvaluationSums_EvhEqSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.ChainCochainPairing
variable {G : Type} [Group G]

theorem PositivityTheory.KB.ChainCochainPairing.evh_eq_sum {m : ℕ} (Φ : (Fin (m + 1) → G) → ℝ) (z : Chn G m) :
    evh Φ z = z.sum fun g r => r * Φ (Fin.partialProd g) := by sorry
