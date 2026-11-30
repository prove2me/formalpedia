-- Prove2me | Theorems.hex_b4.hex_4a.Thm_GlobalTheory_CompanionTheory_NewtonStep_step_of_forall_maximal
-- name    : GlobalTheory.CompanionTheory.NewtonStep.step_of_forall_maximal
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:51:48.37153+00:00
-- url     : https://prove2.me/theorems/b44a0b5f-89eb-5815-ac40-ab2cd66b7ad4
-- title:
--   Newton Step: step of forall maximal
-- statement:
--   The Newton Step construction uses the step of forall maximal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewtonApproximationLocalToGlobal.lean#L21-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewtonApproximationLocalToGlobal.lean#L21-L75

import Mathlib
import Definitions.hex_b6.hex_b6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_Splits
import Definitions.hex_cf.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdempotentLocalInductionStatement
import Definitions.hex_53.hex_32.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemIdempotentComplementIffStatement
import Definitions.hex_ef.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewtonApproximationLocalToGlobal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry CrystallineSemistableComparison CrystallineSemistableComparison.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NewtonStep
variable {S : Type} [CommRing S]

theorem GlobalTheory.CompanionTheory.NewtonStep.step_of_forall_maximal (ϖ : S)
    (H : ∀ m : Ideal S, m.IsMaximal → Step (Ideal.Quotient.mk (compI m) ϖ)) : Step ϖ := by sorry
