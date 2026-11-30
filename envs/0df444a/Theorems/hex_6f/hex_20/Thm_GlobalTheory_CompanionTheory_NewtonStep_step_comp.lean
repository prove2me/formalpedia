-- Prove2me | Theorems.hex_6f.hex_20.Thm_GlobalTheory_CompanionTheory_NewtonStep_step_comp
-- name    : GlobalTheory.CompanionTheory.NewtonStep.step_comp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:59:52.468015+00:00
-- url     : https://prove2.me/theorems/6f20495e-e5f9-5a0c-a36a-5b0b98550704
-- title:
--   Newton Step: step comp
-- statement:
--   The Newton Step construction uses the step comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewtonApproximationOfDichotomy.lean#L41-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewtonApproximationOfDichotomy.lean#L41-L121

import Mathlib
import Definitions.hex_b6.hex_b6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_Splits
import Definitions.hex_62.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PolynomialRootsOfClosedQuotientStatement
import Definitions.hex_7e.hex_03.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AbsolutelyClosedUnitCoefficientRootStatement
import Definitions.hex_61.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewtonPolygonSlopeExistenceStatement
import Definitions.hex_1c.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewtonApproximationOfDichotomy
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

theorem GlobalTheory.CompanionTheory.NewtonStep.step_comp : ∀ {S : Type} [CommRing S] (ϖ : S), ϖ ∈ (⊥ : Ideal S).jacobson →
    ϖ ∈ nonZeroDivisors S → Dich ϖ → Aic (S ⧸ Ideal.span {ϖ ^ 2}) → Step ϖ := by sorry
