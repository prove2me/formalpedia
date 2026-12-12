-- Prove2me | Theorems.hex_66.hex_30.Thm_GlobalTheory_DepthColumn_sec_mul_right
-- name    : GlobalTheory.DepthColumn.sec_mul_right
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T09:24:33.272092+00:00
-- url     : https://prove2.me/theorems/66309e40-3be7-503a-b613-0c6b7b137055
-- title:
--   Depth Column: sec mul right
-- statement:
--   The Depth Column construction uses the sec mul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SplitFrameLatticeFunctional.lean#L30-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SplitFrameLatticeFunctional.lean#L30-L36

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_10.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EmbeddingColumnLatticeIff
import Definitions.hex_89.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DepthLatticeRowMulVecMemModulusScaledCompletion
import Definitions.hex_e8.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PadOneMemSecondBlockTriangular
import Definitions.hex_a6.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DependenceFixed
import Definitions.hex_a1.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceHermitianFrameProperties
import Definitions.hex_02.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UpImageIntegralMatrixMemCompletedHomLattice
import Definitions.hex_3a.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceFrameLatticeOfMovedLattice
import Definitions.hex_3e.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitIdealCompletionAtPlaceEqIntegralAdelesAtPlac
import Definitions.hex_78.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TmulOneMemIntAt
import Definitions.hex_6f.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ValuationEqUniformizerAndUnitAtPrime
import Definitions.hex_04.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FunctionalValuesIntegralVectorsOfIntegerVectors
import Definitions.hex_8f.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AuxiliaryVectorDecompositionEqZero
import Definitions.hex_c9.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitFrameLatticeFunctional
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_1e.hex_1e.Thm_GlobalTheory_FinPl_FrameLat_sec_mul_right
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
open ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.DepthColumn
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.DepthColumn.sec_mul_right (p : GlobalTheory.FinPl.SplitPt D k) (x : k) (b : AE D) : p.sec x * b = p.sec (x * p.pr b) := by sorry
