-- Prove2me | Theorems.hex_72.hex_c9.Thm_P2M_GlobalTheory_LiftLevel_MovedClass_actO_smul__6baa032d8040
-- name    : P2M_GlobalTheory_LiftLevel_MovedClass_actO_smul__6baa032d8040
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:19:52.838581+00:00
-- url     : https://prove2.me/theorems/72c9ca73-d7f5-5a1c-8d57-eeb95d5c7c6d
-- title:
--   P2 M Global Theory Lift Level Moved Class act O smul  6baa032d8040: P2 M Global Theory Lift Level Moved Class act O smul  6baa032d8040
-- statement:
--   The P2 M Global Theory Lift Level Moved Class act O smul  6baa032d8040 construction uses the P2 M Global Theory Lift Level Moved Class act O smul  6baa032d8040 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MovedClassEqPartAddTwoMovedShiftedPoint.lean#L36-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MovedClassEqPartAddTwoMovedShiftedPoint.lean#L36-L38

import Mathlib
import Definitions.hex_5c.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RedMFrMapAdjZero
import Definitions.hex_7d.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CompletedTensorLatticeLatticeVacuumTransport
import Definitions.hex_14.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LatOEqHatA
import Definitions.hex_f8.hex_7e.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_LatMod
import Definitions.hex_e5.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SelfDualCLatP
import Definitions.hex_74.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticFormUnitaryPairAction
import Definitions.hex_bb.hex_31.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_IsLatticeVacuumIffSignedRationalFixed
import Definitions.hex_af.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SelfDualLatticePairingDual
import Definitions.hex_fd.hex_98.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemRangeOfOneTmulMem
import Definitions.hex_12.hex_56.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_NsmulMemHatA
import Definitions.hex_3b.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNsmulIntMemLatO
import Definitions.hex_6b.hex_22.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OffIdempotentScaleMemCompletedTensorLatticeStatement
import Definitions.hex_7e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentPartFinitePointMemShiftedTensorLatticeStatement
import Definitions.hex_86.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MovedClassEqPartAddTwoMovedShiftedPoint
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker GlobalTheory.AdSpan
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000
open GlobalTheory GlobalTheory.LiftLevel GlobalTheory.LiftLevel.MovedClass
open GlobalTheory.LiftLevel
variable {D : D7}

theorem P2M_GlobalTheory_LiftLevel_MovedClass_actO_smul__6baa032d8040 (S T : HSp D) (g : GA D S) (h : GA D T) (c : AE D) (x : WO S T) :
    actO S T g h (c • x) = c • actO S T g h x := by sorry

alias «GlobalTheory».«LiftLevel».«MovedClass».«actO_smul'» := P2M_GlobalTheory_LiftLevel_MovedClass_actO_smul__6baa032d8040
