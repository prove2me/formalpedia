-- Prove2me | Theorems.hex_b5.hex_62.Thm_GlobalTheory_KAvgFinite_finiteDimensional_iSup_range
-- name    : GlobalTheory.KAvgFinite.finiteDimensional_iSup_range
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T20:05:11.102248+00:00
-- url     : https://prove2.me/theorems/b5629113-0264-55a0-b1de-b81329ff2cd3
-- title:
--   KAvg Finite: finite Dimensional i Sup range
-- statement:
--   The KAvg Finite construction uses the finite Dimensional i Sup range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsKProjectorFiniteDim.lean#L64-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsKProjectorFiniteDim.lean#L64-L194

import Mathlib
import Definitions.hex_91.hex_9c.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PseudoCoefficientUpqTrivial
import Definitions.hex_a2.hex_70.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesCharacter
import Definitions.hex_59.hex_d8.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleCoefficientsAnalytic
import Definitions.hex_40.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAdmOnOfFiniteDimensional
import Definitions.hex_16.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IrreducibleUnitaryAdmissible
import Definitions.hex_e1.hex_c1.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PseudoCoefficientExistence
import Definitions.hex_da.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MatrixConclIffOfIsDS
import Definitions.hex_fa.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdmissibleUnitaryKFinite
import Definitions.hex_ae.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactFiniteApproxIdentity
import Definitions.hex_9f.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_KFiniteApproximateIdentity
import Definitions.hex_63.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormDwLeSobNorm
import Definitions.hex_df.hex_77.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsKProjectorFiniteDim
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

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
noncomputable section
open GlobalTheory GlobalTheory.KAvgFinite
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {Kt : Type}

theorem GlobalTheory.KAvgFinite.finiteDimensional_iSup_range {s : Kt → (H →L[ℂ] H)} (hs : ∀ k v, ‖s k v‖ = ‖v‖) (hA : FinMult s) :
    ∀ (d : ℕ) (E : Type) [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E], Module.finrank ℂ E ≤ d →
    ∀ (ρ : Kt → Module.End ℂ E) (ι : Type) (T : ι → E →ₗ[ℂ] H), (∀ i k x, T i (ρ k x) = s k (T i x)) →
    FiniteDimensional ℂ (⨆ i, LinearMap.range (T i) : Submodule ℂ H) := by sorry
