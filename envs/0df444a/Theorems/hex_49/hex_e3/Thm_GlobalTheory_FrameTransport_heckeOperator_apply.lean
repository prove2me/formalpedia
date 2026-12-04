-- Prove2me | Theorems.hex_49.hex_e3.Thm_GlobalTheory_FrameTransport_heckeOperator_apply
-- name    : GlobalTheory.FrameTransport.heckeOperator_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T02:04:36.287389+00:00
-- url     : https://prove2.me/theorems/49e3502c-b810-592e-82e3-0e09afefc55e
-- title:
--   Frame Transport: hecke Operator apply
-- statement:
--   The Frame Transport construction uses the hecke Operator apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SphericalEigenvaluesIndependentOfStandardFrame.lean#L235-L239
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SphericalEigenvaluesIndependentOfStandardFrame.lean#L235-L239

import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_d5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRepApply
import Definitions.hex_7f.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InstCMHostS
import Definitions.hex_5c.hex_27.Def_Formalism_LocalToGlobal_IndefiniteReal_PartsRow
import Definitions.hex_52.hex_43.Def_Formalism_LocalToGlobal_IndefiniteReal_BaseLiftsPackageOfPrimitiveLinks
import Definitions.hex_11.hex_9a.Def_Formalism_LocalToGlobal_Divisibility_TrivialExtensionSideWellFormed
import Definitions.hex_c5.hex_89.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SphericalLabelOperatorsOnHyperspecialFixedVector
import Definitions.hex_b6.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsometryMatchingLatticesMatchesSphericalOps
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_36.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardFramesMatchCompletedLatticesAtPrimeStatement
import Definitions.hex_1b.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceIdempotentSmulMemCompletedSelfDualLatticeStatement
import Definitions.hex_ce.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalEigenvaluesIndependentOfStandardFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Hk3 (Core Good IsSF SchurAll TwoSided FixAll EEc Wcc eH IsLab HoweUnram SphOp hyp)
open GlobalTheory.StdFrame (StdPsi)
attribute [local instance] Formalism.IndefR.principalLevelFrame.instCMHostI
noncomputable section
open GlobalTheory GlobalTheory.FrameTransport
variable {D : D7}
variable {V V' : HSp D} {n : ℕ} {hF : D.host.F = maximalRealSubfield D.host.E}
    {Q : principalLevelFrame.RowPsi V n} {Q' : principalLevelFrame.RowPsi V' n}

theorem GlobalTheory.FrameTransport.heckeOperator_apply (Q : principalLevelFrame.RowPsi V n) (R : Finset (GA D V)) (x : Formalism.AUTREP.GAf D.host.E n → ℂ)
    (h : Formalism.AUTREP.GAf D.host.E n) : principalLevelFrame.Hecke₃ Q R x h = ∑ γ ∈ R, x (h * principalLevelFrame.pre Q γ) := by sorry
