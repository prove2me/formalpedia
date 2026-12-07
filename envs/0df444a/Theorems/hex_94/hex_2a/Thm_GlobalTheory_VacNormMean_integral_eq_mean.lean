-- Prove2me | Theorems.hex_94.hex_2a.Thm_GlobalTheory_VacNormMean_integral_eq_mean
-- name    : GlobalTheory.VacNormMean.integral_eq_mean
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:24:06.705484+00:00
-- url     : https://prove2.me/theorems/942a1741-881a-54a5-af15-a5597a2ae91f
-- title:
--   Vac Norm Mean: integral eq mean
-- statement:
--   The Vac Norm Mean construction uses the integral eq mean property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaLineReadingAdelicNormEqTorusMeanSquare.lean#L31-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaLineReadingAdelicNormEqTorusMeanSquare.lean#L31-L113

import Mathlib
import Definitions.hex_2d.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodModModT
import Definitions.hex_96.hex_b4.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_FDMSubCompact
import Definitions.hex_77.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GinfCSecondCountable
import Definitions.hex_af.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SelfDualLatticePairingDual
import Definitions.hex_c1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsOpenNsmulCompletedHomLatticeFiniteAdelic
import Definitions.hex_b8.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsUniqueAdelicMatrixRealComponentsFinitePart
import Definitions.hex_5a.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralNormSqEqToL2
import Definitions.hex_16.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_VacuumTranslateConjugateJetBound
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_e5.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SelfDualCLatP
import Definitions.hex_e1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsTopologicalRingAE
import Definitions.hex_e7.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLineReadingAdelicNormEqTorusMeanSquare
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_57.hex_f2.Thm_GlobalTheory_SplitCentral_hinj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory IsDedekindDomain UniqueFactorizationMonoid
open scoped Classical Pointwise
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open GlobalTheory.NormSum (Pair Tup minorPol ratG intG Cls gam)
open GlobalTheory.NormDict GlobalTheory.NormExact GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum
open GlobalTheory.SqTop (modT)
open GlobalTheory.BottomIPData (sfB)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (FinPl Lat IsFockVec IsSphOff volQ)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (ip)
open GlobalTheory.Core.Rk.IP (openOff integrand wcoef)
open GlobalTheory.StdLoc (glVol blockIdx)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.NormRatio
open GlobalTheory GlobalTheory.VacNormMean

theorem GlobalTheory.VacNormMean.integral_eq_mean {G V : Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [MeasurableSpace G]
    [BorelSpace G] [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [SecondCountableTopology V]
    [LocallyCompactSpace V] [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure]
    (ν : Measure G) [ν.IsAddLeftInvariant] (Y : G →+ V) (hY : Continuous Y) (P Γ : AddSubgroup G) [Countable Γ]
    (hP : IsOpen (P : Set G)) (Λ : AddSubgroup V) [DiscreteTopology Λ] (hsurj : ∀ v, ∃ p ∈ P, Y p = v)
    (happ : ∀ w, ∃ γ ∈ Γ, γ + w ∈ P) (h1 : ∀ γ ∈ Γ, γ ∈ P → Y γ ∈ Λ) (h2 : ∀ l ∈ Λ, ∃ γ ∈ Γ, γ ∈ P ∧ Y γ = l)
    (hinj : ∀ γ ∈ Γ, γ ∈ P → Y γ = 0 → γ = 0) (𝓕 : Set G) (h𝓕 : IsAddFundamentalDomain Γ 𝓕 ν) (hone : ν 𝓕 = 1)
    (g : G → ℝ) (hg : ∀ γ ∈ Γ, ∀ w, g (γ + w) = g w) (h : V → ℝ) (hh : Continuous h) (hgh : ∀ p ∈ P, g p = h (Y p)) :
    ∫ w in 𝓕, g w ∂ν = ⨍ z in Classical.epsilon (fun Fd => IsAddFundamentalDomain Λ Fd μ), h z ∂μ := by sorry
