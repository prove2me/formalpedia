-- Prove2me | Theorems.hex_c0.hex_c0.Thm_P2M_GlobalTheory_UnitaryBound_inner___005ab4ac7157
-- name    : P2M_GlobalTheory_UnitaryBound_inner___005ab4ac7157
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:55:12.124048+00:00
-- url     : https://prove2.me/theorems/c0c0e3a6-dcd6-51ec-8b52-88cf0197b39e
-- title:
--   P2 M Global Theory Unitary Bound inner   005ab4ac7157: P2 M Global Theory Unitary Bound inner   005ab4ac7157
-- statement:
--   The P2 M Global Theory Unitary Bound inner   005ab4ac7157 construction uses the P2 M Global Theory Unitary Bound inner   005ab4ac7157 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryFactorKernel.lean#L82-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryFactorKernel.lean#L82-L108

import Mathlib
import Definitions.hex_59.hex_d8.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleCoefficientsAnalytic
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_28.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IrreducibleKStableFiniteSubspaceStatement
import Definitions.hex_8c.hex_05.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_KFiniteOrthogonalComplementStatement
import Definitions.hex_94.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntertwinerOfKFiniteVectorsStatement
import Definitions.hex_b5.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmoothIntertwinerExtensionStatement
import Definitions.hex_cf.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InducedIntertwiningIntegralNonzeroStatement
import Definitions.hex_7c.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InducedKFiniteRestrictionStatement
import Definitions.hex_aa.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryFactorKernel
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
noncomputable section
open Filter Topology
open GlobalTheory GlobalTheory.UnitaryBound

theorem P2M_GlobalTheory_UnitaryBound_inner___005ab4ac7157 {n : ℕ} {ε : Fin n → Bool} (I : IndModule ε) (f g : I.fns) :
    ⟪I.ι g, I.ι f⟫_ℂ = ∫ k : KG ε, ⟪g.1 k, f.1 k⟫_ℂ ∂muK ε := by sorry

alias «GlobalTheory».«UnitaryBound».«inner_ι» := P2M_GlobalTheory_UnitaryBound_inner___005ab4ac7157
