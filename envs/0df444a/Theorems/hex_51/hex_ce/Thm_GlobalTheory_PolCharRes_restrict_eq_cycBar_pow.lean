-- Prove2me | Theorems.hex_51.hex_ce.Thm_GlobalTheory_PolCharRes_restrict_eq_cycBar_pow
-- name    : GlobalTheory.PolCharRes.restrict_eq_cycBar_pow
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T10:44:07.608413+00:00
-- url     : https://prove2.me/theorems/51ceb51b-8523-50f2-aaa8-1bd5c7f0cfa3
-- title:
--   Pol Char Res: restrict eq cyc Bar pow
-- statement:
--   The Pol Char Res construction uses the restrict eq cyc Bar pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LadicCharacterRestrictCmFieldEqCyclotomicPow.lean#L50-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LadicCharacterRestrictCmFieldEqCyclotomicPow.lean#L50-L91

import Mathlib
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_16.hex_68.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GaloisRepOfPolarizedCuspidal_01f9d9e3e6759a94
import Definitions.hex_35.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPotCrysAtOfMono0
import Definitions.hex_9d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalAdjoinRange
import Definitions.hex_49.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EqOfPowEqOneOfNormSubLt
import Definitions.hex_c1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RamificationIdxEqOneOfIsSquare
import Definitions.hex_51.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ContinuousIdeleCharLocalFactorization
import Definitions.hex_02.hex_34.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisCharacterEqOneOfTrivialDegreeOneFrobeniusStatement
import Definitions.hex_6f.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AbsNormUnderEqOfInertiaDegOneStatement
import Definitions.hex_3f.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DegreeOnePrimeCMFieldOverSplitMaxRealSubfieldStatement
import Definitions.hex_71.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeckeCharRestrictMaxRealValEqProdAboveStatement
import Definitions.hex_f0.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeckeCharLocalEqOneOfTrivialOnNormsSplitStatement
import Definitions.hex_f6.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousRestrictScalarsHomMaximalRealSubfieldStatement
import Definitions.hex_a1.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LadicCharacterRestrictCmFieldEqCyclotomicPow
import Theorems.hex_5c.hex_9b.Thm_Formalism_DivisionValues_compNorm
import Theorems.hex_d9.hex_11.Thm_Formalism_MainNotions_N_K_Norm_IsConjM_comp
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.HeightCounting GlobalTheory.Pst
  GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.GalOfCusp
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory
open GlobalTheory GlobalTheory.PolCharRes

theorem GlobalTheory.PolCharRes.restrict_eq_cycBar_pow : ∀ (E Ω : Type) [Field E] [NumberField E] [IsCMField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
    (l : ℕ) [Fact l.Prime] (ι : Qbar l ≃+* ℂ) (ν : Formalism.L2.Host.HChar E) (s : ℝ), ν.IsAbsPow s →
    ∀ ψ : Formalism.L2.Host.HChar (maximalRealSubfield E), compNorm E ψ = ν * (GlobalTheory.ThetaPull.thetaChar ν)⁻¹ →
    ∀ (k : ℕ) (μ : G (maximalRealSubfield E) Ω →* (Qbar l)ˣ), IsLAdicCharOf ι (ψ * quadChar E ^ k) μ →
    ∀ m : ℤ, (m : ℝ) = 2 * s → μ.comp (AlgEquiv.restrictScalarsHom (maximalRealSubfield E)) = cycBar E Ω l ^ m := by sorry
