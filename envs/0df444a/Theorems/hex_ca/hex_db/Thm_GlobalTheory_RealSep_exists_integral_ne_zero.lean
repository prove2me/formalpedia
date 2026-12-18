-- Prove2me | Theorems.hex_ca.hex_db.Thm_GlobalTheory_RealSep_exists_integral_ne_zero
-- name    : GlobalTheory.RealSep.exists_integral_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:59:37.809488+00:00
-- url     : https://prove2.me/theorems/cadb4806-7adf-51c6-b511-0149c354dfbe
-- title:
--   Real Sep: exists integral ne zero
-- statement:
--   The Real Sep construction uses the exists integral ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SquareConstantProportionalRegular.lean#L85-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SquareConstantProportionalRegular.lean#L85-L148

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_8b.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RegConst
import Definitions.hex_51.hex_33.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PolynomialRouteSubmodule
import Definitions.hex_5e.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsINeZeroKind
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_e9.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNatDatumSquareFlip
import Definitions.hex_9e.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdmissibleFormConvergentThetaIntegralStatement
import Definitions.hex_ca.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaDistributionRationalPointsInvariantTripleStatement
import Definitions.hex_5d.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationLocalityTensorModelVWStatement
import Definitions.hex_b4.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrongApproximationSplitPlaceSkewHermitianUnitarStatement
import Definitions.hex_eb.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDetOneMulBlockUnitaryDecompositionStatement
import Definitions.hex_99.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaTripleOfSquareGridLatticeCompatibleStatement
import Definitions.hex_18.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BigRouteKernelEqConstMulThetaStatement
import Definitions.hex_6c.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SetIntegralConjugateScaledUnitaryGroupEqStatement
import Definitions.hex_64.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGaussianDatumFlippedFiniteTensorBigRouteStatement
import Definitions.hex_bc.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealPolynomialVectorReachedByRealDatumStatement
import Definitions.hex_b9.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareFlipReachesLocalQuotientClassesStatement
import Definitions.hex_e8.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSquareCommutativityProjection
import Definitions.hex_79.hex_53.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilRepresentationsForTripleStatement
import Definitions.hex_14.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilConvergenceOfSiegelSetStatement
import Definitions.hex_df.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareConstantProportionalRegular
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_3e.hex_6e.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_hst
import Theorems.hex_22.hex_68.Thm_GlobalTheory_ContinuousHomDifferentiable_exists_integral_ne_zero
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField GlobalTheory.ChiGrid GlobalTheory.FunObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open MeasureTheory GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory.ChainFr Matrix
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
open GlobalTheory GlobalTheory.RealSep
open GlobalTheory.BigNZ GlobalTheory.AdelicU
open GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation (spV spW spW₁ spV₁ blkU conjU UB)

theorem GlobalTheory.RealSep.exists_integral_ne_zero (hSA : GlobalTheory.Published.StrongApproxSU) (hK : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.ThetaIntegralsAgree)
    (hLM : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.LocalMatching) {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc} {μ₀ : T}
    (hL : L.Is μ₀) (W : G.Weil) (B : Frames G) (ρ : RealMatch W) (t : T) (i j : Fin D.R.m) (hst : SquareStanding G t) :
    ∃ M : Vol G, M.Is t ∧ ∃ a τ τ' n Φ,
      (∀ w ∈ locPl G t, depthAt G w ≤ n w ∧ IsNatDatum (unifAt w) (n w) (Φ w)) ∧ HasFlip B t ρ i j n Φ τ τ' ∧
      ∃ g g₁, ∫ u in M.fd _, kerBig W (tensT W a τ) g g₁ u ∂M.ν _ ≠ 0 := by sorry
