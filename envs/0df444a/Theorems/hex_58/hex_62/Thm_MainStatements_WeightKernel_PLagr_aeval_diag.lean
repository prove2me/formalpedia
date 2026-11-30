-- Prove2me | Theorems.hex_58.hex_62.Thm_MainStatements_WeightKernel_PLagr_aeval_diag
-- name    : MainStatements.WeightKernel.PLagr.aeval_diag
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T14:17:56.00713+00:00
-- url     : https://prove2.me/theorems/58628d60-c5f1-5300-a558-be52339a731d
-- title:
--   PLagr: aeval diag
-- statement:
--   The PLagr construction uses the aeval diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/LimitMultiplicityWeights/RegularClassIntegrals/AevalConj.lean#L46-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/LimitMultiplicityWeights/RegularClassIntegrals/AevalConj.lean#L46-L55

import Definitions.hex_a5.hex_7b.Def_Development_WeilBound_RepresentationTheoryGL_LimitMultiplicityWeights_RegularClassIntegrals_ClosedGraph
import Mathlib.LinearAlgebra.Lagrange
import Definitions.hex_9b.hex_55.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsSideTer
import Definitions.hex_80.hex_36.Def_Development_WeilBound_RepresentationTheoryGL_LimitMultiplicityWeights_RegularClassIntegrals_AevalConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set GlobalTheory.AutomorphicL2Unitary GlobalTheory.Orb Matrix Polynomial
open scoped ContDiff ComplexConjugate
noncomputable section
open MainStatements MainStatements.WeightKernel MainStatements.WeightKernel.PLagr
variable {n : ℕ}

theorem MainStatements.WeightKernel.PLagr.aeval_diag (l : Fin n → ℂ) (P : ℂ[X]) :
    aeval (diagonal l) P = diagonal fun j => P.eval (l j) := by sorry
