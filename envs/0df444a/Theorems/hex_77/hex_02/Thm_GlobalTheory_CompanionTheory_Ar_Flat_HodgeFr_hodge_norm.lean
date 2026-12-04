-- Prove2me | Theorems.hex_77.hex_02.Thm_GlobalTheory_CompanionTheory_Ar_Flat_HodgeFr_hodge_norm
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.HodgeFr.hodge_norm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:17:46.118511+00:00
-- url     : https://prove2.me/theorems/7702ce1c-b3e4-5448-af72-1cdf7481a2f4
-- title:
--   Hodge Fr: hodge norm
-- statement:
--   The Hodge Fr construction uses the hodge norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CmTypeExteriorLatticeComparison.lean#L397-L464
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CmTypeExteriorLatticeComparison.lean#L397-L464

import Mathlib
import Definitions.hex_3b.hex_96.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsPullWedge
import Definitions.hex_1f.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CmTypeLatticeComparisonStatement
import Definitions.hex_0f.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComponentPointCmEigenFrameStatement
import Definitions.hex_fb.hex_92.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeGramLinearCombinationStatement
import Definitions.hex_6d.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeFormOfIsHodgeGram
import Definitions.hex_4b.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeGramPullbackIff
import Definitions.hex_48.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_WedgeLatticeGenerator
import Definitions.hex_db.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GagaLineGeneratorEmbedding
import Definitions.hex_a2.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_AlternatingMapSumSmulEqDetSmul
import Definitions.hex_1c.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GermStalkClosedPointToBaseChange
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_0f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaUniformisationComplexAbelianVariety
import Definitions.hex_ef.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPolAVPullbackOfIsLocalRing
import Definitions.hex_43.hex_97.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HolomorphicUniformizationTangentUnimodularRiemann
import Definitions.hex_04.hex_83.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HolUnifCompareIsogenyStatement
import Definitions.hex_af.hex_e7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LiePush
import Definitions.hex_00.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OneArc
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_62.hex_53.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CmTypeExteriorLatticeComparison
import Theorems.hex_4e.hex_a7.Thm_PositivityTheory_HtPt_Mb_centre

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
open MonoidalCategory CartesianMonoidalCategory MonObj
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.HodgeFr

theorem GlobalTheory.CompanionTheory.Ar.Flat.HodgeFr.hodge_norm : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) [NumberField c.F] (Y : Model Xo c (algebraMap (𝓞 c.F) c.F)) (U : Set (Xo.XF c)) (Z : CptOver Y U) (S : Finset ℕ) (Ω : Type) [Field Ω] (K : Type) [Fintype K] (J : K → Type) [∀ k, Fintype (J k)] (y : (Σ k, J k) → Ω) (𝔐 : HodgeCpt Y S y) (τ : CMType H) (i : Z.Ω →+* Ω) (j : Z.V →+ 𝔐.Li) (a : ⋀[Z.Ω]^D.p Z.V) (b : ⋀[Z.Ω]^D.q Z.V) (a' : ⋀[Ω]^D.p 𝔐.Li) (b' : ⋀[Ω]^D.q 𝔐.Li) (φ : FrameFn Xo c) (s : c.F →+* ℂ) (t₀ : ℝ) (z : Spec (CommRingCat.of ℂ) ⟶ 𝔐.X) (hc : genPt 𝔐.ξ ⤳ centre z) (bp : Fin D.p → 𝔐.Li) (bq : Fin D.q → 𝔐.Li) (Γ : Matrix (Fin D.p) (Fin D.p) ℂ) (Δ : Matrix (Fin D.q) (Fin D.q) ℂ) (α κ : Ω) (u : ℂ), CptIn.IsTie Z 𝔐 i j → IsLineFn U τ.1 φ → IsLineGenOn (Z.eig τ.1) (Z.eig (ComplexEmbedding.conjugate τ.1)) D.p D.q a b Z.genFib → Represents Y U τ.1 Z.M a b φ → HasInfNorm U τ.1 φ s t₀ → CptIn.IsPullWedge i j a a' → CptIn.IsPullWedge i j b b' → 𝔐.Interior z → (∀ a : c.F, ValAt 𝔐.ξ z (𝔐.cst a) (s a)) → (𝔐.V (.inl τ)).IsFrameAt bp ⟨centre z, hc⟩ → (𝔐.V (.inr τ)).IsFrameAt bq ⟨centre z, hc⟩ → 𝔐.M.GramAt 𝔐.t.PP.L z bp Γ → 𝔐.M.GramAt 𝔐.t.PP.L z bq Δ → Γ.PosDef → Δ.PosDef → a' = α • exteriorPower.ιMulti Ω _ bp → b' = κ • exteriorPower.ιMulti Ω _ bq → ValAt 𝔐.ξ z (α / κ) u → Real.log ‖u‖ + (Real.log ‖Γ.det‖ - Real.log ‖Δ.det‖) / 2 = t₀ := by sorry
