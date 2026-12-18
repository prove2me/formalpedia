-- Prove2me | Theorems.hex_67.hex_1d.Thm_GlobalTheory_LevelSeries_series_bound
-- name    : GlobalTheory.LevelSeries.series_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T01:17:42.873269+00:00
-- url     : https://prove2.me/theorems/671da022-32ff-5d9c-a67f-5adcf409330b
-- title:
--   Level Series: series bound
-- statement:
--   The Level Series construction uses the series bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SerIntAtOfSeriesRat.lean#L137-L239
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SerIntAtOfSeriesRat.lean#L137-L239

import Mathlib
import Definitions.hex_2a.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValRingLocRing
import Definitions.hex_9a.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCcIsEquivAtSerOfOneMapRowOfFive
import Definitions.hex_ef.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLettersHarmMemHHa
import Definitions.hex_29.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsTorsionFreeIntOf
import Definitions.hex_7d.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsConjLatUnimodBd
import Definitions.hex_46.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsHalfIdem
import Definitions.hex_55.hex_97.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LowestWeightVectorsAtRows
import Definitions.hex_9f.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHomogeneousOfRowDeg
import Definitions.hex_8d.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsThetaFunOOfThetaAt
import Definitions.hex_eb.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmPureTensorOOfFinite
import Definitions.hex_75.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralValuesAlgebraicPointsIffValueNonnegStatement
import Definitions.hex_62.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_IntegralValueOfChartValues
import Definitions.hex_43.hex_0d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ModelAt
import Definitions.hex_0e.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNumerator
import Definitions.hex_17.hex_4f.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_TwistSeries
import Definitions.hex_3c.hex_30.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_RationalRayLevels
import Definitions.hex_cf.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VacuumPairUniformLevelBoundStatement
import Definitions.hex_2c.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCentralFlipThetaTranslateHalfLevelStatement
import Definitions.hex_3b.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLevelSeriesTranslateBoundedDenominatorStatement
import Definitions.hex_43.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RealRationalPointActsHarmonicSubstitutionStatement
import Definitions.hex_90.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLevelPointsTranslateMeanOfIntegralCombinatStatement
import Definitions.hex_1f.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFormsThetaShortSeriesIdentityStatement
import Definitions.hex_5d.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitSupportedClassScalarMemValuationRingStatement
import Definitions.hex_1e.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReferenceTupleSecondSplittingCharacterStatement
import Definitions.hex_69.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UniformisedCoverIsDictionaryFrameCompatibleStatement
import Definitions.hex_57.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoreConstantsEqVacuumIdentityUpToPhaseStatement
import Definitions.hex_8a.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VacuumIdentityConstantsCoverOfDominantPinsStatement
import Definitions.hex_82.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarmonicMapExtremalVectorEqPhaseSmulLettersStatement
import Definitions.hex_f5.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemIntegralFormsOfRationalAndLocalSpansStatement
import Definitions.hex_cc.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistDeterminantMulIntegralFormsRayClassCoverStatement
import Definitions.hex_5a.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SerIntAtOfSeriesRat
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_b3.hex_4c.Thm_Formalism_FN_WDiv_series_bound
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_a8.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_lt
import Theorems.hex_61.hex_01.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_lt
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_c5.hex_6e.Thm_Formalism_MainNotions_G_EpDef_lt
import Theorems.hex_ac.hex_27.Thm_GlobalTheory_Chow_IsBlockHomogeneous_rename
import Theorems.hex_d4.hex_81.Thm_GlobalTheory_HolDS_IsHolChamber_lt
import Theorems.hex_73.hex_b2.Thm_P2M_GlobalTheory_SW_RecSum_what__64d88fdf33d4
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level Host
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open GlobalTheory.SingleDatum GlobalTheory.CoverRead
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
open GlobalTheory.LevelSeries
noncomputable section
open GlobalTheory GlobalTheory.LevelSeries
set_option maxHeartbeats 2000000

theorem GlobalTheory.LevelSeries.series_bound {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D} {V W : HSp D} {χV χW : (AE D)ˣ →* Circle}
    {om : GA D V × GA D W →* Module.End ℂ (WO V W → ℂ)} {ΛV : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)}
    {ΛW : Submodule (𝓞 D.host.E) (Fin W.rank → D.host.E)} {sW : D.what₂.Tau → Matrix (Fin W.rank) (Fin W.rank) ℂ}
    {f₀ : WO V W → ℂ} (hP : VacPair ψ θ V W χV χW om ΛV ΛW sW f₀) {r : ℕ} (hr : W.rank = r) (hodd : Odd r)
    {χ : Formalism.L2.Host.HChar D.host.E} {M₀ : ℕ} (hχ : ChiData χW χ M₀) (hM₀ : M₀ ≠ 0)
    {H : Geo.Tor.Host D.host.E} {Dw : Datum H} {BW : D.what₂.Tau → Matrix (Fin W.rank) (Fin W.rank) ℂ}
    {lt : LtN Dw V.rank ≃ FVar D W.rank V.rank} {wa : (D.host.E →+* ℂ) × ℕ → ℕ} (hpq : W.rank = Dw.p + Dw.q)
    (hΨ : ∀ τ : D.host.E →+* ℂ, InPsi H τ ↔ ∃ ρ, τ = tauE D ρ) (hB : ∀ τ, IsONBasis (gramAt D W τ) (sW τ) (BW τ) Dw.p)
    (hlt : IsLetters Dw lt) (hDom : Dom wa V.rank) (hLast : LastPos Dw wa) {l : ℕ} (hl : l.Prime) {s : GA D V} (hs : s ∈ GfC V) :
    ∃ c : ℕ, ∀ (l₂ : Geo.Tor.Level H) (pd : ℕ) (Xo : Moduli Dw l₂) (c₂ : Coeff l₂) (σ : c₂.F →+* ℂ) (U : Unf Xo c₂ σ r)
      (dict : GA D W → Σ k, Frame (U.X k).Ψ r) (ι : Dw.La →ₗ[𝓞 D.host.E] (Fin W.rank → D.host.E))
      (x₀ : (D.host.E →+* ℂ) → Matrix (Fin r) (Fin r) ℂ) (mu : GA D W → ℂ) (cc : U.Comp → ℂ),
      l₂.M = M₀ * pd → Nat.Coprime pd M₀ → Nat.Coprime pd l → Nat.Coprime l₂.M (GlobalTheory.Tow.badN D) → l₂.A = 1 → l₂.GoodAt l →
      (∀ τ, relab c₂ σ τ = τ) → GoodEmb c₂ σ → IsDict U W hr dict ι x₀ → FrameTie U W hr x₀ sW BW →
      CcIs θ V W hr U dict mu x₀ om f₀ cc → χ.ValuesIn (-1 / 2) σ →
      ∀ (la : HeightOneSpectrum (𝓞 c₂.F)) (O : Subring ℂ), ((l : ℕ) : 𝓞 c₂.F) ∈ la.asIdeal → ValRing σ la O →
      ∀ (e : AE D) (P : Finset (Formalism.L2.DIV.Pl D.host.E)) (Φ φ : WO V W → ℂ), IsIdemSum e P →
        (∀ PP ∈ P, ((l₂.M : ℕ) : 𝓞 D.host.E) ∈ PP.asIdeal) →
        GlobalTheory.IndefiniteRowSideFullHecke.TwistSeries.IsLevelFn (cA D e) (latO V W ΛV ΛW fun _ => True) l₂.M Φ → (∀ x, Φ x ∈ O) →
        IsThetaAt ψ (symplO V W) (heisO ψ V W) (cA D e) (latO V W ΛV ΛW fun _ => True) 1 f₀ Φ φ →
      ∀ Q ∈ HHa Dw.mult V.rank ℂ ComplexEmbedding.conjugate (InPsi H) (fun τ i => wa (τ, i)), (∀ mo, Q.coeff mo ∈ O) →
        ∃ (m : ℕ) (β : Fin m → ℂ) (f : Fin m → Rul Xo c₂), (∀ k, β k ∈ O ∧ f k ∈ sec Xo c₂ wa V.rank ∧
          rdU U (f k) ∈ Formalism.L2.Pj.holSub0 U.X (laU U wa V.rank) ∧ GlobalTheory.GoodPts.BddAll Xo c₂ la 1 (f k)) ∧
          ∀ g : GA D W, (l : ℂ) ^ c * thetaKO om s g (stdF ψ θ V W sW BW φ (MvPolynomial.rename lt Q)) =
            ∑ k, β k * ((lieFac Dw (xiR D) wa : ℂ) * (cc (dict g).1 * mu g * rdU U (f k) (dict g).1 (dict g).2)) := by sorry
