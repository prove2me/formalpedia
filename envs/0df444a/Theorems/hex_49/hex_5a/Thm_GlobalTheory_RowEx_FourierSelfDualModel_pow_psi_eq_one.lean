-- Prove2me | Theorems.hex_49.hex_5a.Thm_GlobalTheory_RowEx_FourierSelfDualModel_pow_psi_eq_one
-- name    : GlobalTheory.RowEx.FourierSelfDualModel.pow_psi_eq_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T07:14:54.305406+00:00
-- url     : https://prove2.me/theorems/495a7c2c-1d34-5332-b0f9-2f43b7e71874
-- title:
--   Fourier Self Dual Model: pow psi eq one
-- statement:
--   The Fourier Self Dual Model construction uses the pow psi eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CosetDatumVectorFiniteHeisenbergCombination.lean#L41-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CosetDatumVectorFiniteHeisenbergCombination.lean#L41-L61

import Definitions.hex_21.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_TwistPlacesOffPrimeQZero
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_f1.hex_51.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DictAt
import Definitions.hex_69.hex_84.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_ThetaIntegralsAgree
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_ea.hex_c6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ToricSymbols
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_57.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsThetaAtOfVac
import Definitions.hex_af.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SelfDualLatticePairingDual
import Definitions.hex_3d.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCosetExpansionExpDepth
import Definitions.hex_25.hex_38.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ThetaAtEqSumHeisOfFourierSum
import Definitions.hex_d7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdempotentMulEqZeroOfOrthogonal
import Definitions.hex_a7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CmHostImaginaryGeneratorNeZero
import Definitions.hex_bb.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SmulEqZeroOfInf
import Definitions.hex_ca.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemGridPairWeilLatticeIffStandardOfHalfStatement
import Definitions.hex_75.hex_96.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsHalfCosetRepresentativesCardDvdStatement
import Definitions.hex_f7.hex_23.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HalfLatticeCharSumDetectsNsmulMultipleStatement
import Definitions.hex_6c.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CosetDatumVectorFiniteHeisenbergCombination
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim
open Formalism.L2.Host (HChar)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RowEx
open GlobalTheory GlobalTheory.RowEx GlobalTheory.RowEx.FourierSelfDualModel
open GlobalTheory.RowTest GlobalTheory.FunObj Formalism.IndefR.Datum

theorem GlobalTheory.RowEx.FourierSelfDualModel.pow_psi_eq_one {D : D7} (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (Λ : AddSubgroup (WO S T)) (e : AE D) (k : ℕ)
    (hLL : ∀ u ∈ Λ, IsHalf e u → ∀ y ∈ Λ, IsHalf (cA D e) y → ψ (symplO S T u y) = 1)
    {x y : WO S T} (hx : IsHalf e x) (hkx : k • x ∈ Λ) (hy : IsHalf (cA D e) y) (hky : k • y ∈ Λ) :
    ψ (symplOH S T x y) ^ (2 * k * k) = 1 := by sorry
