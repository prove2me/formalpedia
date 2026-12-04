-- Prove2me | Theorems.hex_4c.hex_24.Thm_GlobalTheory_TorusWtFin_exp_injOn
-- name    : GlobalTheory.TorusWtFin.exp_injOn
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:41:59.047156+00:00
-- url     : https://prove2.me/theorems/4c241117-8606-5ff0-987a-aa5961a29b94
-- title:
--   Torus Wt Fin: exp inj On
-- statement:
--   The Torus Wt Fin construction uses the exp inj On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FiniteTorusWeightsFiniteDimensionalSubspace.lean#L75-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FiniteTorusWeightsFiniteDimensionalSubspace.lean#L75-L99

import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_30.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteTorusWeightsFiniteDimensionalSubspace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.GKModule GlobalTheory.RealInd GlobalTheory.OpTrace
open GlobalTheory.SmoothGlob (lieSet)
open GlobalTheory.Dec (IsHaarSub HasInfChar UEquiv gelfVal)
open GlobalTheory.Orb (IsPseudoCoeff ujMat ujRep)
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.TorusWtFin
open Complex

theorem GlobalTheory.TorusWtFin.exp_injOn : Set.InjOn (fun x : ℝ => Complex.exp ((x : ℂ) * Complex.I)) {x | ∃ k : ℤ, x = k} := by sorry
