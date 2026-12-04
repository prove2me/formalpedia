-- Prove2me | Theorems.hex_bb.hex_6a.Thm_GlobalTheory_CompanionTheory_EisRk1Theta_continuous_translatedIntegrand
-- name    : GlobalTheory.CompanionTheory.EisRk1Theta.continuous_translatedIntegrand
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:24:39.44843+00:00
-- url     : https://prove2.me/theorems/bb6a8c63-eca8-5fc7-a22c-ac0731ea582d
-- title:
--   Eis Rk1 Theta: continuous translated Integrand
-- statement:
--   The Eis Rk1 Theta construction uses the continuous translated Integrand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousSetIntegralOfContinuousUncurry.lean#L68-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousSetIntegralOfContinuousUncurry.lean#L68-L79

import Mathlib
import Definitions.hex_9c.hex_b3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_RankOneEisenstein_Theta2Integral
import Definitions.hex_83.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzBruhatUniformSummableMajorantStatement
import Definitions.hex_fe.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSetIntegralOfContinuousUncurry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology
open scoped NumberField.AdeleRing
open PositivityTheory.EisRk1 GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Adele2 GroundTheory.Automorphic.GodementSection IdeleGroup
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisRk1Theta
variable {K : Type*} [Field K] [NumberField K]

theorem GlobalTheory.CompanionTheory.EisRk1Theta.continuous_translatedIntegrand (w : InfinitePlace K) {Φ : (Fin 2 → 𝔸[K]) → ℂ}
    (hΦ : Φ ∈ schwartzBruhat2 K) (μ : HeckeCharacter K) :
    Continuous (Function.uncurry (translatedIntegrand w Φ μ)) := by sorry
