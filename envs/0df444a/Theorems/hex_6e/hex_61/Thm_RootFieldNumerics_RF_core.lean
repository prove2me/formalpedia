-- Prove2me | Theorems.hex_6e.hex_61.Thm_RootFieldNumerics_RF_core
-- name    : RootFieldNumerics.RF.core
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:29:49.428001+00:00
-- url     : https://prove2.me/theorems/6e614fc9-7c5d-52f8-90e6-dd402d75099b
-- title:
--   RF: core
-- statement:
--   The RF construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/TauInInjective.lean#L26-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/TauInInjective.lean#L26-L157

import Definitions.hex_6e.hex_69.Def_Development_WeilBound_CoreStatements_FlagImmersions_SpecMapFactorisation
import Definitions.hex_08.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CptFlatInputsOfPropZ
import Definitions.hex_20.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsFlatHermHodgeCptConst
import Definitions.hex_f1.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PropZProvedStatement
import Definitions.hex_29.hex_01.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateFreeCmTypeWeightStatement
import Definitions.hex_9f.hex_33.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsSandwichOfHodgeTateFreeStatement
import Definitions.hex_2b.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointExistsUniqueEmbeddingStatement
import Definitions.hex_a3.hex_4d.Def_Development_WeilBound_CoreStatements_FlagImmersions_TauInInjective
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e9.hex_5a.Thm_Formalism_MainNotions_Gaps_SizeBoundsAlt_Herm_had
import Theorems.hex_9f.hex_09.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hF
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_6d.hex_9b.Thm_GlobalTheory_CompanionTheory_Ar_GrNorm_core
import Theorems.hex_3d.hex_23.Thm_GlobalTheory_CompanionTheory_Ar_LiePull_core
import Theorems.hex_12.hex_8f.Thm_GlobalTheory_FamSiegel_core
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_20.hex_df.Thm_GlobalTheory_HerbrandAlg_core
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf
import Theorems.hex_68.hex_1c.Thm_GlobalTheory_JetSer_IntTrans_core
import Theorems.hex_9e.hex_4f.Thm_GlobalTheory_SS_Dil_core
import Theorems.hex_23.hex_00.Thm_GlobalTheory_SS_FrobTorsion_core
import Theorems.hex_9b.hex_76.Thm_GlobalTheory_SS_LinCore_core
import Theorems.hex_67.hex_1c.Thm_GlobalTheory_SectionRingIso_core
import Theorems.hex_0a.hex_02.Thm_GlobalTheory_SepPoints_MeetsFibres_inf
import Theorems.hex_06.hex_ea.Thm_GlobalTheory_TorsFrameInt_core
import Theorems.hex_35.hex_be.Thm_GlobalTheory_UT_MixedConv_core
import Theorems.hex_d4.hex_4f.Thm_GlobalTheory_UU_SpecialPairing_core
import Theorems.hex_b5.hex_d0.Thm_GlobalTheory_UU_SymSec_core
import Theorems.hex_e8.hex_3a.Thm_GlobalTheory_UnRep_WeakApprox_core
import Theorems.hex_4d.hex_0b.Thm_GlobalTheory_ZH_MulExtend_core
import Theorems.hex_c7.hex_1d.Thm_GlobalTheory_ZM_SymmCommutant_core
import Theorems.hex_cd.hex_6b.Thm_GroundTheory_Arith_Toric_IsRationalPolyhedral_inf
import Theorems.hex_c2.hex_1e.Thm_PositivityTheory_HtPt_Gi_core
import Theorems.hex_bb.hex_2f.Thm_PositivityTheory_Xgn_KernelRankAlgebraic_core
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open RootFieldNumerics RootFieldNumerics.RF
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
set_option maxHeartbeats 1600000

theorem RootFieldNumerics.RF.core (hSm : SmoothLine) (hLc : LocalCmp) (hNu : Numerics) (hF : HT.FarguesHodgeTate) {l : Level H}
    {Xo : Moduli D l} {c : Coeff l} [NumberField c.F] {Y : Model Xo c (algebraMap (𝓞 c.F) c.F)} {U : Set (Xo.XF c)}
    (Z : CptOver Y U) (φ : FrameFn Xo c) (τ : CMType H) (N : LogNorms c.F) {S : Finset ℕ} {Ω : Type} [Field Ω]
    {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {y : (Σ k, J k) → Ω} (𝔐 : HodgeCpt Y S y)
    (Fl : 𝔐.Flag) (xdeg : CMType H × Fin (D.p + D.q) → K → ℤ) (e : CMType H × Fin (D.p + D.q) → Ω)
    (hx : CMType H × Fin (D.p + D.q) → HermLine J) (n : ℕ) (hflat : FlatOnModel Z τ.1 φ)
    (hinf : ∀ s, HasInfNorm U τ.1 φ s (N.inf s)) (hconj : ∀ s, N.inf (ComplexEmbedding.conjugate s) = N.inf s)
    (hfin : ∀ p κ, HasFinNorm U τ.1 φ p κ (N.fin p κ)) (had : N.IsAdelic)
    (hNdeg : N.deg = ((D.p : ℝ) - D.q) / 2 *
      (Real.eulerMascheroniConstant + Real.log (2 * Real.pi) - Real.log (hostRd E) - hostLval H))
    (hgp : genPt 𝔐.ξ₀ = genPt (Z.ξ₀ ≫ Y.j)) (hbir : Birational y) (hvar : IsArithVar (mCoordIdeal y) n)
    (hroot : Fl.RootLines xdeg e) (hhod : ∀ r, Fl.IsHodgeLine r (e r) (hx r)) (hxa : ∀ r, (hx r).a = xdeg r)
    (h2S : 2 ∈ S) (hdS : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr E → p ∈ S) (hfree : ∀ p ∈ S, HT.HTFree 𝔐 p)
    (hpq : 0 < D.p + D.q)
    (hnum : ∀ p : ℕ, p.Prime → p ∉ S → ∀ (a : ⋀[Ω]^D.p 𝔐.Li) (b : ⋀[Ω]^D.q 𝔐.Li), a ≠ 0 → b ≠ 0 →
      (∃ x f, IsCoeffAt (𝔐.V (.inl τ)) (𝔐.V (.inr τ)) D.p D.q a b x f) →
      NumTrivMod (lineLat (𝔐.V (.inl τ)) (𝔐.V (.inr τ)) D.p D.q a b) (p : Ω)) :
    ∃ (F' : Type) (_ : Field F') (_ : NumberField F') (ψ : F' →+* Ω) (A : HermLine J) (Sf : FlatHerm y ψ A),
      OverInt y ψ ∧ IsSmoothHerm A ∧ A.a = ∑ i, xdeg (τ, i) ∧
      (∀ (z : Spec (CommRingCat.of ℂ) ⟶ 𝔐.X) (w : (Σ k, J k) → ℂ), w ∈ mcPts (mCoordIdeal y) → CoordsAt 𝔐.ξ y z w →
        𝔐.Interior z → A.h w = ∏ i, (hx (τ, i)).h w) ∧
      NearRecord (D.p + D.q) S (hostRd E) (hostLval H) Sf.ht := by sorry
