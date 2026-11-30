-- Prove2me | Theorems.hex_8e.hex_90.Thm_GlobalTheory_TailPrimeSum_main
-- name    : GlobalTheory.TailPrimeSum.main
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:01:20.073674+00:00
-- url     : https://prove2.me/theorems/8e90427b-bbc6-59c5-91c7-a73f5f47d3da
-- title:
--   Tail Prime Sum: main
-- statement:
--   The Tail Prime Sum construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/SumLevelTailMulLogPrimesLe.lean#L84-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/SumLevelTailMulLogPrimesLe.lean#L84-L129

import Mathlib
import Definitions.hex_53.hex_8d.Def_Formalism_LocalToGlobal_CharacterGerms_ValuationChoiceHypothesis
import Definitions.hex_ae.hex_72.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_LevelsUsedBalancedValueOrbitSums
import Definitions.hex_a8.hex_65.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SumLevelTailMulLogPrimesLe
import Theorems.hex_1c.hex_9c.Thm_GlobalTheory_FlowProgramme_main
import Theorems.hex_fe.hex_bf.Thm_GlobalTheory_LevelsOrbits_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.UnitaryBoundIntegral
open GlobalTheory GlobalTheory.TailPrimeSum

theorem GlobalTheory.TailPrimeSum.main : Formalism.UnitaryBoundIntegral.ThBounds ∧ ∀ (k : ℕ) (Q : Finset ℕ), 1 ≤ k → (∀ p ∈ Q, p.Prime) →
    ∑ p ∈ Q, thl k p * Real.log p ≤ 20 / k := by sorry
