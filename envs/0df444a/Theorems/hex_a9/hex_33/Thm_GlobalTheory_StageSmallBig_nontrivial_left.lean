-- Prove2me | Theorems.hex_a9.hex_33.Thm_GlobalTheory_StageSmallBig_nontrivial_left
-- name    : GlobalTheory.StageSmallBig.nontrivial_left
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T01:44:50.034151+00:00
-- url     : https://prove2.me/theorems/a9335e05-271a-56bc-8280-8f462d49369a
-- title:
--   Stage Small Big: nontrivial left
-- statement:
--   The Stage Small Big construction uses the nontrivial left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StageKernelIntegrablePolynomialBound.lean#L44-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StageKernelIntegrablePolynomialBound.lean#L44-L54

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_62.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RatInOfUnit
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_82.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NegIdxOfIsStd
import Definitions.hex_c8.hex_a1.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_AuxiliaryPrimeNeTypePrime
import Definitions.hex_69.hex_84.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_ThetaIntegralsAgree
import Definitions.hex_17.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocalMatchingOfHoweDualityStatement
import Definitions.hex_12.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleMatchExistenceStatement
import Definitions.hex_69.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareTowerStageFiniteCompatStatement
import Definitions.hex_74.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TowerStageSeesawDictionaryFramesSignatures
import Definitions.hex_33.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialThetaPairingExistsStatement
import Definitions.hex_e8.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaIntNeZero
import Definitions.hex_d2.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StageKernelIntegrablePolynomialBound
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta IsDedekindDomain NumberField Finset
open Formalism.DivisionValues (vw)
open Formalism.L2.Host (HChar)
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.RowTest
open GlobalTheory.CMVal (IsHeckeL)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
open GlobalTheory.SqTop
open GlobalTheory.ConstRatio (NegIdx Factor)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open MeasureTheory
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.StageSmallBig

theorem GlobalTheory.StageSmallBig.nontrivial_left {Pr Pf Pi : Type} [AddCommGroup Pr] [Module ℂ Pr] [AddCommGroup Pf] [Module ℂ Pf]
    [AddCommGroup Pi] [Module ℂ Pi] [Nontrivial Pi] (e : Pr ⊗[ℂ] Pf ≃ₗ[ℂ] Pi) : Nontrivial Pr := by sorry
