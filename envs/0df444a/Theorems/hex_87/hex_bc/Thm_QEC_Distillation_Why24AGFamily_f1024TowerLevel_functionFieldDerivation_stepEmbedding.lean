-- Prove2me | Theorems.hex_87.hex_bc.Thm_QEC_Distillation_Why24AGFamily_f1024TowerLevel_functionFieldDerivation_stepEmbedding
-- name    : QEC.Distillation.Why24AGFamily.f1024TowerLevel_functionFieldDerivation_stepEmbedding
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-19T09:17:19.344096+00:00
-- url     : https://prove2.me/theorems/87bc740c-7116-4ad2-9ee4-3b38e8141e46
-- title:
--   Why24 AGFamily: f1024 Tower Level function Field Derivation step Embedding
-- statement:
--   The canonical function-field derivations commute with the actual
--   embedding of one constructed tower level into its successor.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Distillation/ConstantOverheadProtocol/AlgebraicGeometryFamily.lean#L3089-L3133
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Distillation/ConstantOverheadProtocol/AlgebraicGeometryFamily.lean#L3089-L3133

import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Data.Fin.Rev
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.Unramified.Dedekind
import Mathlib.RingTheory.Valuation.Discrete.RankOne
import Mathlib.RingTheory.Valuation.LocalSubring
import Definitions.hex_4d.hex_5f.Def_QEC_Coding_AlgebraicGeometry_Towers_ArtinSchreier
import Definitions.hex_eb.hex_1e.Def_QEC_Coding_AlgebraicGeometry_Codes_Evaluation
import Definitions.hex_03.hex_8d.Def_QEC_Coding_AlgebraicGeometry_Codes_CodeDuality
import Definitions.hex_6e.hex_2f.Def_QEC_Coding_AlgebraicGeometry_Places_AffinePlaceDegree
import Definitions.hex_c2.hex_e9.Def_QEC_Coding_AlgebraicGeometry_Differentials_Differential
import Definitions.hex_3b.hex_8b.Def_QEC_Coding_AlgebraicGeometry_Differentials_DifferentialLocal
import Definitions.hex_f8.hex_e8.Def_QEC_Coding_AlgebraicGeometry_Places_FullConstantField
import Definitions.hex_c6.hex_25.Def_QEC_Coding_AlgebraicGeometry_Towers_GarciaStichtenothParameters
import Definitions.hex_d8.hex_94.Def_QEC_Coding_AlgebraicGeometry_Residues_Inverse_FibreDirectFactor
import Definitions.hex_69.hex_37.Def_QEC_Coding_AlgebraicGeometry_Places_InverseInfinityFibre
import Definitions.hex_9e.hex_c0.Def_QEC_Coding_AlgebraicGeometry_Residues_Local_ResidueProduct
import Definitions.hex_ac.hex_67.Def_QEC_Coding_AlgebraicGeometry_Places_RationalPlace
import Definitions.hex_8d.hex_46.Def_QEC_Coding_AlgebraicGeometry_Differentials_RatFuncDifferentialOrder
import Definitions.hex_77.hex_9b.Def_QEC_Coding_AlgebraicGeometry_RiemannRoch_PolarDegree
import Definitions.hex_e3.hex_e5.Def_QEC_Coding_AlgebraicGeometry_RiemannRoch_Theorem
import Definitions.hex_ae.hex_08.Def_QEC_Coding_QuditQubitConversion_FiniteField
import Definitions.hex_e3.hex_e7.Def_QEC_Distillation_ConstantOverheadProtocol_WeightedTriorthogonalCSS
import Definitions.hex_c1.hex_ea.Def_QEC_Distillation_ConstantOverheadProtocol_AlgebraicGeometryFamily
set_option autoImplicit false
open QEC QEC.Distillation QEC.Distillation.Why24AGFamily
open QEC.Coding
open QEC.Coding.AlgebraicGeometry.FunctionFieldDifferential
open QEC.Coding.AlgebraicGeometry.GarciaStichtenothParameters
open scoped Polynomial.Bivariate WithZero
open Polynomial
noncomputable section
attribute [local instance] QEC.Distillation.Why24AGFamily.f1024CharTwo
attribute [local instance] QEC.Distillation.Why24AGFamily.f1024TowerF2CharTwo
attribute [local instance] QEC.Distillation.Why24AGFamily.f1024TowerF3CharTwo
attribute [instance] F1024TowerStageData.fieldInst
  F1024TowerStageData.rationalAlgebraInst
  F1024TowerStageData.finiteDimensionalInst
  F1024TowerStageData.separableInst
  F1024TowerStageData.constantAlgebraInst
  F1024TowerStageData.constantRationalTowerInst
  F1024TowerStageData.polynomialAlgebraInst
  F1024TowerStageData.polynomialRationalTowerInst
  F1024TowerStageData.charTwoInst

theorem QEC.Distillation.Why24AGFamily.f1024TowerLevel_functionFieldDerivation_stepEmbedding
    (height : ℕ) (u : F1024TowerLevel height) :
    functionFieldDerivation (k := F1024)
        (F := F1024TowerLevel (height + 1))
        (algebraMap (F1024TowerLevel height)
          (F1024TowerLevel (height + 1)) u) =
      algebraMap (F1024TowerLevel height)
        (F1024TowerLevel (height + 1))
        (functionFieldDerivation (k := F1024)
          (F := F1024TowerLevel height) u) := by sorry
