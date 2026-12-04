-- Prove2me | Theorems.hex_5b.hex_d1.Thm_GlobalTheory_unitaryRep_inner_map
-- name    : GlobalTheory.unitaryRep_inner_map
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T22:53:19.577509+00:00
-- url     : https://prove2.me/theorems/5bd15dd0-e60a-5ebd-9015-6d9515b006b0
-- title:
--   Global Theory: unitary Rep inner map
-- statement:
--   The Global Theory construction uses the unitary Rep inner map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IntegrableMatrixCoeffCyclicSpan.lean#L17-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IntegrableMatrixCoeffCyclicSpan.lean#L17-L21

import Definitions.hex_91.hex_9c.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PseudoCoefficientUpqTrivial
import Definitions.hex_a2.hex_70.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesCharacter
import Definitions.hex_59.hex_d8.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleCoefficientsAnalytic
import Definitions.hex_40.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAdmOnOfFiniteDimensional
import Definitions.hex_16.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IrreducibleUnitaryAdmissible
import Definitions.hex_e1.hex_c1.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PseudoCoefficientExistence
import Definitions.hex_56.hex_62.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegrableMatrixCoeffCyclicSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.GKModule GlobalTheory.RealInd GlobalTheory.OpTrace
open GlobalTheory.SmoothGlob (lieSet)
open GlobalTheory.Dec (IsHaarSub HasInfChar IsSqIntIrr)
open GlobalTheory.Orb (ujMat ujRep CcMat IsBiFinite IsUnitEquiv IsCharFn IsRegSS cent HasOrbInt quotMeas)
open GlobalTheory.AutomorphicL2Unitary (IsTopIrreducible)
open GlobalTheory.HCChar GlobalTheory.Published GlobalTheory.Published.Langlands
open scoped InnerProductSpace Topology ENNReal ComplexConjugate
open GlobalTheory

theorem GlobalTheory.unitaryRep_inner_map {n : ℕ} {ε : Fin n → Bool} {U : Type} [NormedAddCommGroup U]
    [InnerProductSpace ℂ U] {π : UJ ε →* (U →L[ℂ] U)} (hπ : IsUnitaryRep π) (h : UJ ε) (x y : U) :
    ⟪π h x, π h y⟫_ℂ = ⟪x, y⟫_ℂ := by sorry
