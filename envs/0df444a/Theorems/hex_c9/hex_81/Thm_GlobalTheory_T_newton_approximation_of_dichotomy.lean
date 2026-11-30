-- Prove2me | Theorems.hex_c9.hex_81.Thm_GlobalTheory_T_newton_approximation_of_dichotomy
-- name    : GlobalTheory.T.newton_approximation_of_dichotomy
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T21:02:08.05528+00:00
-- url     : https://prove2.me/theorems/c981c02d-4f74-59f1-ae53-87ded1f7211f
-- title:
--   T: newton approximation of dichotomy
-- statement:
--   The T construction uses the newton approximation of dichotomy property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewtonApproximationOfDichotomyStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewtonApproximationOfDichotomyStatement.lean#L6-L7

import Mathlib
import Definitions.hex_1c.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewtonApproximationOfDichotomy
import Definitions.hex_b6.hex_b6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_Splits
import Definitions.hex_51.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewtonApproximationOfDichotomyStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry CrystallineSemistableComparison CrystallineSemistableComparison.R
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.newton_approximation_of_dichotomy : ∀ {S : Type} [CommRing S] (ϖ : S), ϖ ∈ (⊥ : Ideal S).jacobson → ϖ ∈ nonZeroDivisors S → Dich ϖ → Aic (S ⧸ Ideal.span {ϖ ^ 2}) → Step ϖ := by sorry
