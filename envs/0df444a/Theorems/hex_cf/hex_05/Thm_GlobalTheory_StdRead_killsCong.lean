-- Prove2me | Theorems.hex_cf.hex_05.Thm_GlobalTheory_StdRead_killsCong
-- name    : GlobalTheory.StdRead.killsCong
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:34:17.049741+00:00
-- url     : https://prove2.me/theorems/cf059fe1-9453-5d47-97de-35beec2cae4d
-- title:
--   Std Read: kills Cong
-- statement:
--   The Std Read construction uses the kills Cong property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BottomTriangleUnitConstant.lean#L160-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BottomTriangleUnitConstant.lean#L160-L173

import Mathlib
import Definitions.hex_9d.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsApprox
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_dd.hex_88.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SplitPart
import Definitions.hex_a3.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApplyAt0Smul
import Definitions.hex_2c.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DefiniteThetaPairTermsNormsIndependentRepresenta
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_bd.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsVacuumConjOfNegHermitianSpace
import Definitions.hex_89.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OddEigenvectorUniqueUpToUnit
import Definitions.hex_3c.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBottomPairBigMemberTwistedTuple
import Definitions.hex_73.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BottomPairsExistEveryTupleOfCmThetaHypotheses
import Definitions.hex_2b.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockVacuumRealRestrictionGaussianEntire
import Definitions.hex_bf.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerModelComplexConjugateNegFormStatement
import Definitions.hex_61.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicVacuumStandardLatticesReadsThetaStatement
import Definitions.hex_b0.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OddEisensteinRatioAlgebraicUnitStatement
import Definitions.hex_e2.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareNuConductorExponentsPosProdEqModulusStatement
import Definitions.hex_61.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealIndicatorReadsNormPowMulIntertwinedVacuumStatement
import Definitions.hex_a2.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetIndicatorReadsAsTranslateCurveTheta
import Definitions.hex_ee.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilActionIntegralPointCosetVectorEqStatement
import Definitions.hex_b1.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralActionUnitCharacterEigenStatement
import Definitions.hex_b9.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardPairFirstConjEqSumCosetIndicatorsStatement
import Definitions.hex_95.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitDetCharacterIntegralFramePowEqOneStatement
import Definitions.hex_ec.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralMatrixFrameCompletedStandardLatticeStatement
import Definitions.hex_49.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharacterFiniteIdeleValueEqStatement
import Definitions.hex_54.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BottomTriangleUnitConstant
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_fe.hex_f3.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_pt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped Classical Pointwise
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open Formalism.MainNotions.TaylorLogMetric (VC embT tor0 lamOf Th La Iop Qbar lamC)
open Formalism.MainNotions.StandardLatticesGL3 (TT stdL pt oddE0 Wd La0 Crv inc OhE IntU)
open GlobalTheory.NormSum (Pair intG)
open GlobalTheory.FunObj.SqNum (hatId CongOne skewLat unitBlock cosetVec)
open GlobalTheory.NormExact (Reads Setup IsFinIdl HasFinPart finPt)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (InId IsUnitDet unitChar stdFst)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.StdRead
open GlobalTheory GlobalTheory.StdRead
variable {D : D7}
variable {T : Type} {L : LevCh D T} {sc : GlobalTheory.ChiGrid.Consts}
open GlobalTheory.FunObj.SqNum GlobalTheory.FunObj.StdDatum GlobalTheory.Mem.Col2.SplitChar

theorem GlobalTheory.StdRead.killsCong {μ₀ : T} (hL : L.Is μ₀) (G : GlobalTheory.ChiGrid.GridData L sc) (t : T) (i j : Fin D.R.m) :
    KillsCong (G.nu t i (j + 1)) (GlobalTheory.SqTop.modT G t) := by sorry
