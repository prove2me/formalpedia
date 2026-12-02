-- Prove2me | Theorems.hex_60.hex_5b.Thm_GlobalTheory_CompanionTheory_EtReduction_pow_div_pow_succ
-- name    : GlobalTheory.CompanionTheory.EtReduction.pow_div_pow_succ
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T10:44:42.487238+00:00
-- url     : https://prove2.me/theorems/605b88d5-5aa1-5148-b8ce-497a34648b01
-- title:
--   Et Reduction: pow div pow succ
-- statement:
--   The Et Reduction construction uses the pow div pow succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PowDivPowSucc.lean#L38-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PowDivPowSucc.lean#L38-L40

import Mathlib
import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
import Definitions.hex_4e.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowDivPowSucc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EtReduction
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.CompanionTheory.EtReduction.pow_div_pow_succ (n : ℕ) : l ^ (n + 1) / l ^ n = l := by sorry
