-- Prove2me | Theorems.hex_6e.hex_e8.Thm_MainStatements_WeightKernel_PLagr_cd_mul
-- name    : MainStatements.WeightKernel.PLagr.cd_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:42:48.476071+00:00
-- url     : https://prove2.me/theorems/6ee8ca56-ea5c-4b5a-bdb4-acd0288eab29
-- title:
--   PLagr: cd mul
-- statement:
--   The PLagr construction uses the cd mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/LimitMultiplicityWeights/RegularClassIntegrals/AevalConj.lean#L14-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/LimitMultiplicityWeights/RegularClassIntegrals/AevalConj.lean#L14-L18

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

theorem MainStatements.WeightKernel.PLagr.cd_mul {F G : Mx n → Matrix (Fin n) (Fin n) ℂ} (hF : ∀ a b, ContDiff ℝ ∞ (fun Y => F Y a b))
    (hG : ∀ a b, ContDiff ℝ ∞ (fun Y => G Y a b)) : ∀ a b, ContDiff ℝ ∞ (fun Y => (F Y * G Y) a b) := by sorry
