-- Prove2me | Theorems.hex_7c.hex_f5.Thm_GlobalTheory_BottomRallis_norm_eq
-- name    : GlobalTheory.BottomRallis.norm_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-11T06:00:53.635261+00:00
-- url     : https://prove2.me/theorems/7cf5ab4b-4b7a-562d-a5b9-c91341009fcb
-- title:
--   Bottom Rallis: norm eq
-- statement:
--   The Bottom Rallis construction uses the norm eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeckeFormAnisoOfGlobalEuler.lean#L115-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeckeFormAnisoOfGlobalEuler.lean#L115-L153

import Mathlib
import Definitions.hex_1b.hex_df.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IntegrandSZero
import Definitions.hex_d3.hex_81.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SiegelWeilFock
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_4a.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSplitOfIsInertAt
import Definitions.hex_92.hex_3d.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_FlatZetaIntegral
import Definitions.hex_9a.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PartialNormalizingFactorProductAnalyticNeZeroStatement
import Definitions.hex_33.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HolomorphicContinuationValueEqDivMulStatement
import Definitions.hex_f7.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlatFamilyZetaConvergenceHolomorphyStatement
import Definitions.hex_4b.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubledLatticeHeightFunPropertiesStatement
import Definitions.hex_48.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoublingEulerProductFarRightStatement
import Definitions.hex_a2.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoublingSphericalFactorizationOfWeilDualPairStatement
import Definitions.hex_1f.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnramifiedDoublingIntegralSplitPlaceAdelicStatement
import Definitions.hex_2e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnramifiedDoublingIntegralInertAdelicStatement
import Definitions.hex_9a.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SphericalParameterBoundSplitPlaceStatement
import Definitions.hex_41.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SphericalParameterBoundNonsplitPlacesStatement
import Definitions.hex_5a.hex_43.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnramifiedDoublingIntegralInertPlaceStatement
import Definitions.hex_cd.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeckeFormOfDoubling
import Definitions.hex_c7.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FockVectorFiniteUnderCompactCommutingCartanStatement
import Definitions.hex_0c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicIwasawaDoubledGroupSelfDualLatticeStatement
import Definitions.hex_1d.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlobalFormAniso
import Definitions.hex_cb.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelWeilAnisotropicGlobalFormOfDoublingStatement
import Definitions.hex_9c.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantOneMemCuspFormsOfWittIndexZeroStatement
import Definitions.hex_59.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantFunctionHasTrivialRepSatakeParametersStatement
import Definitions.hex_8c.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialLTrivialRepTwistEqProdHeckeLStatement
import Definitions.hex_dd.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeFormAnisoOfGlobalEuler
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_86.hex_b0.Thm_Formalism_MainNotions_Lnk_up
import Theorems.hex_57.hex_5b.Thm_GlobalTheory_CommonField_HomOf_up
import Theorems.hex_3c.hex_87.Thm_GlobalTheory_NormSign_norm_eq
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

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
noncomputable section
open GlobalTheory GlobalTheory.BottomRallis
variable {D : D7}

theorem GlobalTheory.BottomRallis.norm_eq (hP : GlobalTheory.FunPr.Hypotheses₂) {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D} {A B : HSp D}
    {χA χB : (AE D)ˣ →* Circle} {sA : RealMat A} {sB : RealMat B} {t : ℕ} {cA : CptF A} {a : GL (Fin A.rank) (AE D)}
    {om : WRep A B} {ν : Measure (WO A B)} {𝓕 : Set (WO A B)} (hPair : Pair ψ θ A B χA χB sA sB t cA a om ν 𝓕)
    (hA : wittIndex A = 0) (hB : wittIndex B = 0) {LA : Lat A} {LB : Lat B} {Sf : Finset (FinPl D)}
    {Φ : WO A B → ℂ} (hF : IsFockVec ψ θ A B sA sB Φ) (hU : Unram ψ A B χB LA LB Sf Φ Φ)
    (m : Measure (GA D A)) (mH : Measure (GA D B)) [m.IsHaarMeasure] [mH.IsHaarMeasure]
    (hint : ∃ s₁ : ℝ, s₁ < (t : ℝ) / 2 ∧
      IntegrableOn (integrand om m ν 𝓕 LA a Φ Φ (fun _ => 1) (fun _ => 1) s₁) (openOff A LA Sf) m)
    (l : ℕ → ℂ) (hl : ∀ i < A.rank,
      HolValueAt (LFun.charL χB⁻¹ (Sf : Set (FinPl D))) ((t : ℂ) / 2 + (A.rank : ℂ) / 2 - i) (l i)) :
    petersson B mH (up om m Φ (fun _ => 1)) (up om m Φ (fun _ => 1)) =
      volQ B mH * volQ A m * ((∏ i ∈ Finset.range A.rank, l i) /
        LFun.dSfun D.host.E (Sf : Set (FinPl D)) A.rank B.rank ((t : ℂ) / 2)) *
        ∫ g in openOff A LA Sf, wcoef om ν 𝓕 Φ Φ g ∂m := by sorry
