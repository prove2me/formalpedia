-- Prove2me | Theorems.hex_d5.hex_51.Thm_GlobalTheory_Core_Rk_IP_innerProduct_convergent
-- name    : GlobalTheory.Core.Rk.IP.innerProduct_convergent
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T15:33:31.376451+00:00
-- url     : https://prove2.me/theorems/d551ba63-3723-5cc4-9d8c-014405e5c762
-- title:
--   IP: inner Product convergent
-- statement:
--   The IP construction uses the inner Product convergent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnitaryThetaInnerProductFormulaConvergentRange.lean#L36-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnitaryThetaInnerProductFormulaConvergentRange.lean#L36-L155

import Mathlib
import Definitions.hex_1b.hex_df.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IntegrandSZero
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_92.hex_3d.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_FlatZetaIntegral
import Definitions.hex_bb.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__WeilRepresentationUnitaryPair_ea616377c41c0a47
import Definitions.hex_0e.hex_1e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_UnifModGrowthOfIsUnifModerate
import Definitions.hex_aa.hex_82.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_EisRegularAtOfEisPoleLE
import Definitions.hex_74.hex_fc.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_WeilSiegelFormulaUnitary
import Definitions.hex_6c.hex_e8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelEisensteinContinuationOfDoublingMethod_c7975a4d50dc59a4
import Definitions.hex_11.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ImportsBis
import Definitions.hex_17.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsWeilDatumHermitianSpaceDoubledStatement
import Definitions.hex_fc.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoublingMapThetaIdentityAnyWeilDataStatement
import Definitions.hex_d9.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SiegelWeilSectionDoublingEqMatrixCoefficientStatement
import Definitions.hex_65.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoublingVectorFockPairIsCompactFiniteStatement
import Definitions.hex_32.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoublingSiegelWeilSectionMemDegeneratePrincipalSStatement
import Definitions.hex_0c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicIwasawaDoubledGroupSelfDualLatticeStatement
import Definitions.hex_1c.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeesawFubiniTwoLiftsModerateGrowthKernelsStatement
import Definitions.hex_2c.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaKernelModerateGrowthBothVariablesStatement
import Definitions.hex_55.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CuspFormsArchimedeanKFiniteStarCompMemStatement
import Definitions.hex_9b.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaKernelNormSqModerateGrowthLargeStatement
import Definitions.hex_da.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaIntegralEqSiegelEisensteinOfWeilRangeStatement
import Definitions.hex_42.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoublingBasicIdentityFlatSectionCuspFormsStatement
import Definitions.hex_eb.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilDatumAtPlaceEqLatticeIntertwinerMulDetChar
import Definitions.hex_1e.hex_b7.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasChr
import Definitions.hex_20.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryThetaInnerProductFormulaConvergentRange
import Theorems.hex_86.hex_b0.Thm_Formalism_MainNotions_Lnk_up

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate Matrix NNReal
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (FinPl RealMat Lat IsFockVec IsSphOff HidaSetting volQ)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (ip delta swSec sZero IsKFinVec ThetaClause SectionClause CoefClause)
open GlobalTheory.Mem.Th (CptF)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Core.Rk.IP
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk GlobalTheory.Core.Rk.IP

theorem GlobalTheory.Core.Rk.IP.innerProduct_convergent : GlobalTheory.Published.CuspRapidDecay → GlobalTheory.Published.WeilSiegelFormulaUnitary → GlobalTheory.Published.SiegelEisensteinContinuation → ∀ D : D7, ∀ (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (A B : HSp D) (χA χB : (AE D)ˣ →* Circle) (sA : RealMat A) (sB : RealMat B) (t : ℕ) (cA : CptF A) (a : GL (Fin A.rank) (AE D)) (om : GlobalTheory.Core.Rk.IP.WRep A B) (ν : Measure (WO A B)) (𝓕 : Set (WO A B)), Pair ψ θ A B χA χB sA sB t cA a om ν 𝓕 → (wittIndex B = 0 ∨ wittIndex B < t) → A.rank < t → ∀ (m : Measure (GA D A)) (mH : Measure (GA D B)), m.IsHaarMeasure → mH.IsHaarMeasure → ∀ Φ₁ Φ₂, IsFockVec ψ θ A B sA sB Φ₁ → IsFockVec ψ θ A B sA sB Φ₂ → ∀ u₁ ∈ A0 θ A cA, ∀ u₂ ∈ A0 θ A cA, UpConv om m mH Φ₁ u₁ ∧ UpConv om m mH Φ₂ u₂ ∧ Integrable (fun g => wcoef om ν 𝓕 Φ₁ Φ₂ g * rcoef m u₁ u₂ g) m ∧ petersson B mH (up om m Φ₁ u₁) (up om m Φ₂ u₂) = volQ B mH * ∫ g, wcoef om ν 𝓕 Φ₁ Φ₂ g * rcoef m u₁ u₂ g ∂m := by sorry
