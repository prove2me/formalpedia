-- Prove2me | Theorems.hex_54.hex_53.Thm_MainStatements_WeightKernel_PLagr_conj_pow
-- name    : MainStatements.WeightKernel.PLagr.conj_pow
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T14:17:59.776978+00:00
-- url     : https://prove2.me/theorems/5453e2e6-73e4-5bf7-b643-699c6d67102f
-- title:
--   PLagr: conj pow
-- statement:
--   The PLagr construction uses the conj pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/LimitMultiplicityWeights/RegularClassIntegrals/AevalConj.lean#L34-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/LimitMultiplicityWeights/RegularClassIntegrals/AevalConj.lean#L34-L36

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

theorem MainStatements.WeightKernel.PLagr.conj_pow (g g' D : Matrix (Fin n) (Fin n) ℂ) (h1 : g' * g = 1) (h2 : g * g' = 1) (k : ℕ) :
    (g' * D * g) ^ k = g' * D ^ k * g := by sorry
