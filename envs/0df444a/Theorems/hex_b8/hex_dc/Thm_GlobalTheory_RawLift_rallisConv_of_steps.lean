-- Prove2me | Theorems.hex_b8.hex_dc.Thm_GlobalTheory_RawLift_rallisConv_of_steps
-- name    : GlobalTheory.RawLift.rallisConv_of_steps
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:52:59.942234+00:00
-- url     : https://prove2.me/theorems/b8dca7d9-992a-509c-b77c-c397442df965
-- title:
--   Raw Lift: rallis Conv of steps
-- statement:
--   The Raw Lift construction uses the rallis Conv of steps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RallisConvOfSteps.lean#L23-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RallisConvOfSteps.lean#L23-L40

import Mathlib
import Definitions.hex_ef.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LengthPosOfPosDef
import Definitions.hex_22.hex_45.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWeilDatumOOneOfRankZero
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_5a.hex_78.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LagFrameIsLagFrame
import Definitions.hex_ef.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RallisInnerProductKernelIdentityStatement
import Definitions.hex_07.hex_35.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SiegelWeilSumDoubleIntegralExchangeCuspFormsStatement
import Definitions.hex_54.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LagrangianGraphsSumEqMatrixCoeffIntegralStatement
import Definitions.hex_41.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RallisNonGraphLagrangianSumEqZeroCuspidalStatement
import Definitions.hex_1f.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousLagTerm
import Definitions.hex_a4.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RallisConvOfSteps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RawLift
open GlobalTheory GlobalTheory.RawLift

theorem GlobalTheory.RawLift.rallisConv_of_steps : ∀ D : D7, SWPair D → EisAbs D → KerAbs D → TermMove D → TermInv D → CuspKill D → RallisConv D := by sorry
