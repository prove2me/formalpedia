-- Prove2me | Theorems.hex_59.hex_ea.Thm_PositivityTheory_KB_ChainCochainPairing_evh_single
-- name    : PositivityTheory.KB.ChainCochainPairing.evh_single
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T15:59:55.32255+00:00
-- url     : https://prove2.me/theorems/59eac2c9-c770-5813-ad22-0bc1345b5fff
-- title:
--   Chain Cochain Pairing: evh single
-- statement:
--   The Chain Cochain Pairing construction uses the evh single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/EvaluationSums/EvhEqSum.lean#L13-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/EvaluationSums/EvhEqSum.lean#L13-L15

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

theorem PositivityTheory.KB.ChainCochainPairing.evh_single {m : ℕ} (Φ : (Fin (m + 1) → G) → ℝ) (g : Fin m → G) (r : ℝ) :
    evh Φ (Finsupp.single g r) = r * Φ (Fin.partialProd g) := by sorry
