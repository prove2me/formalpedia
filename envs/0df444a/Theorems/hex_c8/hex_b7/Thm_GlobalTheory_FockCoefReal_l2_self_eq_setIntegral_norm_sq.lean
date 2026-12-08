-- Prove2me | Theorems.hex_c8.hex_b7.Thm_GlobalTheory_FockCoefReal_l2_self_eq_setIntegral_norm_sq
-- name    : GlobalTheory.FockCoefReal.l2_self_eq_setIntegral_norm_sq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T22:28:08.072314+00:00
-- url     : https://prove2.me/theorems/c8b76e9f-ba95-5b33-bd90-6ca558f21172
-- title:
--   Fock Coef Real: l2 self eq set Integral norm sq
-- statement:
--   The Fock Coef Real construction uses the l2 self eq set Integral norm sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/JointHarmonicsLowestKTypeCoefficientReal.lean#L28-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/JointHarmonicsLowestKTypeCoefficientReal.lean#L28-L34

import Mathlib
import Definitions.hex_5c.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_RealLowestKTypeCoeffSquareIntegrable
import Definitions.hex_e6.hex_b8.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HalfLinearCocycle
import Definitions.hex_7b.hex_e8.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_HeckeCharacterParameters
import Definitions.hex_2d.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FockCoefficientEqConstMulLowestKTypeCoefficientStatement
import Definitions.hex_c7.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HarmonicFockVectorsKilledByLoweringAdaptedBasisStatement
import Definitions.hex_be.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LabelAtRealPlaceEqEmbeddingOverReflexFieldStatement
import Definitions.hex_01.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DiscreteSeriesModelHolomorphicPositiveSignsFirstStatement
import Definitions.hex_72.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaLiftDatumIsNonzeroFockVacuumStatement
import Definitions.hex_37.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaLiftPairingLowestWeightSchurPolarisationStatement
import Definitions.hex_96.hex_82.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVectorsInnerEqFockInnerProductMulNorm
import Definitions.hex_fe.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MixedLaplacianKillsProductOfMinors
import Definitions.hex_92.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramNegTransposeDiag
import Definitions.hex_84.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HolomorphicLowestType
import Definitions.hex_5e.hex_ae.Def_Formalism_LocalToGlobal_IndefiniteReal_ExistsChosenExtremalVector
import Definitions.hex_bf.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_JointHarmonicsLowestKTypeCoefficientReal
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_36.hex_e0.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_Van_l2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
open GlobalTheory.LiftRows
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.AdelicScalar GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues
noncomputable section
open GlobalTheory GlobalTheory.FockCoefReal

theorem GlobalTheory.FockCoefReal.l2_self_eq_setIntegral_norm_sq {X : Type} [MeasurableSpace X] (μ : Measure X) (𝓧 : Set X) (f : X → ℂ) :
    l2 μ 𝓧 f f = ((∫ w in 𝓧, ‖f w‖ ^ 2 ∂μ : ℝ) : ℂ) := by sorry
