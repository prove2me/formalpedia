-- Prove2me | Theorems.hex_d7.hex_9f.Thm_GlobalTheory_SquareIdent_square_ident
-- name    : GlobalTheory.SquareIdent.square_ident
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:36:52.249483+00:00
-- url     : https://prove2.me/theorems/d79fe0da-161f-52a6-8199-9b85ad71af35
-- title:
--   Square Ident: square ident
-- statement:
--   The Square Ident construction uses the square ident property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PolynomialRouteSubmodule.lean#L338-L433
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PolynomialRouteSubmodule.lean#L338-L433

import Mathlib
import Definitions.hex_21.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_TwistPlacesOffPrimeQZero
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_f1.hex_51.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DictAt
import Definitions.hex_69.hex_84.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_ThetaIntegralsAgree
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_ea.hex_c6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ToricSymbols
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_27.hex_c3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityReal_e92bbcc59ed05d18
import Definitions.hex_1b.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BigThetaKernelIntegrable
import Definitions.hex_21.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BigRouteKernelIntegrableOnUnitaryQuotientStatement
import Definitions.hex_4c.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareThetaTripleHypothesesOfStandingStatement
import Definitions.hex_b1.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VolIntegrableOnIff
import Definitions.hex_62.hex_40.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRelOfLocalMatching
import Definitions.hex_0e.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemSBOfIsNatDatum
import Definitions.hex_40.hex_db.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_Zact
import Definitions.hex_4f.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RegularisedComparison
import Definitions.hex_c0.hex_47.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaKernelLeftInvariantRationalUnitary
import Definitions.hex_7c.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TripleFrameBaseExists
import Definitions.hex_b7.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TripleFrameCompatibility
import Definitions.hex_e8.hex_33.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SeesawFramesWeilEquivalence
import Definitions.hex_d6.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RouteDatumMemAlgebraicVectorsGridFrames
import Definitions.hex_4d.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeisenbergDerivativeMemFockAlgebraicThetaVectors
import Definitions.hex_a1.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsAlgebraicVectorThetaTransformHeisenbergDer
import Definitions.hex_be.hex_63.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsAddEquivSymplecticCoordsOrientedModel
import Definitions.hex_a0.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaTransformGaussianVacuumIsFiniteDatumStatement
import Definitions.hex_33.hex_12.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeisenbergDerivativeRealPlacePureDatumStatement
import Definitions.hex_ac.hex_76.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsHeisenbergDerivativeArchimedeanDirectionStatement
import Definitions.hex_11.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ArchimedeanPreimageRealPlaceLineStatement
import Definitions.hex_2d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockVacuaTripleProportionalToNonzero
import Definitions.hex_e7.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmallRouteDatumMemAlgebraicVectorsGridFrames
import Definitions.hex_0a.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsDatumLinear
import Definitions.hex_5b.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SignedUnitaryGroupCompat
import Definitions.hex_da.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealPolynomialVectorReachedByRealDatum
import Definitions.hex_56.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVectorProductMulPolynomials
import Definitions.hex_51.hex_33.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PolynomialRouteSubmodule
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open MeasureTheory GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory.ChainFr Matrix
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
open GlobalTheory GlobalTheory.SquareIdent

theorem GlobalTheory.SquareIdent.square_ident : GlobalTheory.Published.HoweDualityReal → GlobalTheory.FunPr.Hypotheses₂ → GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.ThetaIntegralsAgree → GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.LocalMatching → GlobalTheory.SquareSt.WeilConvergence → GlobalTheory.SquareSt.LocalMatching → GlobalTheory.SquareSt.ThetaIntegralsAgree → BigR fun {D} _ _ _ _ T _ _ _ _ _ R sc => ∀ (G : GridData R.toLevCh sc) (W : G.Weil), W.Over R → ∀ (B : Frames G)
  (ρ : RealMatch W), ρ.Over R → ∀ i j : Fin D.R.m, ∃ r : Submodule ℂ (PolRoute G (.grid i (j + 1)) (.grid (i + 1) (j + 1)) (.grid (i + 1) j) ×
    PolRoute G (.grid i (j + 1)) (.grid i j) (.grid (i + 1) j)), (∀ a, ∃ b, (a, b) ∈ r) ∧ (∀ b, ∃ a, (a, b) ∈ r) ∧ r ≠ ⊤ ∧
  ∀ ρ' : RealMatch W, ρ'.vX = ρ.vX → ρ'.vT = ρ.vT → ρ'.rel i j = r → ∀ t : T, ∃ c : ℂ, ∀ M : Vol G, M.Is t → ∀ Θ Θ',
    IsMatched B t ρ' i j Θ Θ' → ∀ g g₁, ∃ z, zdeg z ≠ 0 ∧ SquareConv W M Θ Θ' z g g₁ ∧
      zdeg z * ∫ u in M.fd _, kerBig W Θ g g₁ u ∂M.ν _ = c * ∫ u in M.fd _, translates z (kerSmall W Θ' g g₁) u ∂M.ν _ := by sorry
