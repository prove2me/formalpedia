-- Prove2me | Theorems.hex_b5.hex_98.Thm_GlobalTheory_CompanionTheory_HtLink_exists_chart
-- name    : GlobalTheory.CompanionTheory.HtLink.exists_chart
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:50:27.983005+00:00
-- url     : https://prove2.me/theorems/b5982a8a-0eaa-50e6-af33-2edf336f4b66
-- title:
--   Ht Link: exists chart
-- statement:
--   The Ht Link construction uses the exists chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PowValIntCast.lean#L35-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PowValIntCast.lean#L35-L179

import Mathlib
import Definitions.hex_c5.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsHTAtIff
import Definitions.hex_a1.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsDualBC
import Definitions.hex_50.hex_18.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatPar
import Definitions.hex_4d.hex_6e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_OverZpOfInFibre
import Definitions.hex_98.hex_76.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HTChartExistsHoldsStatement
import Definitions.hex_df.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateChartIntegralStatement
import Definitions.hex_f8.hex_18.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelExistsUniqueAct
import Definitions.hex_94.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PowValIntCast
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_12.hex_72.Thm_GlobalTheory_ArtinKernel_exists_chart
import Theorems.hex_55.hex_b8.Thm_GlobalTheory_DenseFibreIso_exists_chart
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_d1.hex_57.Thm_GlobalTheory_HolSecAlg_exists_chart
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_4d.hex_99.Thm_GlobalTheory_LocalLift_exists_chart
import Theorems.hex_4b.hex_11.Thm_GlobalTheory_PowUnif_exists_chart
import Theorems.hex_df.hex_85.Thm_GlobalTheory_PullHermitian_exists_chart
import Theorems.hex_e7.hex_d1.Thm_GlobalTheory_RootConst_exists_chart
import Theorems.hex_6f.hex_4b.Thm_GlobalTheory_SS_WeakNeronEx_exists_chart
import Theorems.hex_3b.hex_c4.Thm_GlobalTheory_SelfCube_exists_chart
import Theorems.hex_2e.hex_b8.Thm_GlobalTheory_SymmetricSemicharacter_exists_chart
import Theorems.hex_5f.hex_99.Thm_GlobalTheory_T_HTChartExists_holds
import Theorems.hex_4b.hex_02.Thm_GlobalTheory_T_hodge_tate_chart_integral
import Theorems.hex_d9.hex_ca.Thm_GlobalTheory_T_section_eq_zero_of_values
import Theorems.hex_ef.hex_1a.Thm_GlobalTheory_T_torsion_embedding_geometric_points
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_66.hex_9e.Thm_GlobalTheory_ThetaModelGroup_exists_chart
import Theorems.hex_93.hex_60.Thm_GlobalTheory_TorusNil_exists_chart
import Theorems.hex_60.hex_09.Thm_GlobalTheory_ZH_ToImm_exists_chart
import Theorems.hex_14.hex_87.Thm_GlobalTheory_ZM_CoordChart_exists_chart
import Theorems.hex_64.hex_c0.Thm_GlobalTheory_ZM_LocalCoord_exists_chart
import Theorems.hex_bb.hex_20.Thm_GlobalTheory_ZM_OpenFamily_exists_chart
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_ea.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_ArithVariety_exists_chart_5599c818fd08
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_b3.hex_6a.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hsub
import Theorems.hex_9b.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Out_WeightPf_exists_chart
import Theorems.hex_f6.hex_32.Thm_ReciprocityTheory_L2DbarEstimates_exists_chart

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HtLink
open PositivityTheory.HtPt.Htat
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT
open GlobalTheory.CompanionTheory.Ar.HTTie

theorem GlobalTheory.CompanionTheory.HtLink.exists_chart (h876 : type_of% @GlobalTheory.T.section_eq_zero_of_values) (h450 : type_of% @GlobalTheory.T.torsion_embedding_geometric_points)
    (h758 : type_of% @GlobalTheory.T.HTChartExists_holds) (h576 : type_of% @GlobalTheory.T.hodge_tate_chart_integral)
    {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} (D : Datum H) {X : Scheme.{0}}
    [IsLocallyNoetherian X] (t : SAB H X) {Ω : Type} [Field Ω] [CharZero Ω] (ξ : Sp Ω ⟶ X) (hξ : IsCptGen ξ)
    (hall : ∀ q : X, genPt ξ ⤳ q)
    {Li : Type} [AddCommGroup Li] [Module Ω Li] (M : LieModel t.G ξ Li) (ρ : 𝓞 E →+* Module.End Ω Li)
    (hρ : M.IsActOf t.act.act ρ) (p m : ℕ) [Fact p.Prime] {ev : D.La → (Over.mk ξ ⟶ t.G)} {ζ₀ : Ωˣ}
    (hev : IsParam D t ξ (p ^ m) ev ζ₀) (hprop : IsProper (pullback.snd t.G.hom ξ))
    (hfull : FullTorsion t.G ξ (p ^ m)) (hrk : 2 * Module.finrank Ω Li = Module.finrank ℤ D.La)
    (u : Fin (D.p + D.q) → D.La) (hu : IsPolLattice (cmConj E) p D.EF u)
    (π : Multiplicative (Fin (D.p + D.q) → 𝓞 E) →* LevGrp D.La p m)
    (e : (Fin (D.p + D.q) → 𝓞 E) →+ (Fin (D.p + D.q) → 𝓞 E) →+ ZMod (p ^ m))
    (hπ : ∀ z, π (Multiplicative.ofAdd z) = lev p m (∑ k, z k • u k))
    (he : ∀ z z', e z z' = ((D.EF (∑ k, z k • u k) (∑ k, z' k • u k) : ℤ) : ZMod (p ^ m)))
    (hsurj : Function.Surjective π)
    (hker : ∀ y, π (Multiplicative.ofAdd y) = 1 ↔ ∃ y', y = (p ^ m) • y')
    (halt : ∀ y, e y y = 0)
    (hadj : ∀ (a : 𝓞 E) (y z : Fin (D.p + D.q) → 𝓞 E),
      e (a • y) z = e y (RingOfIntegers.mapRingEquiv (cmConj E) a • z))
    (hes : ∀ φ : (Fin (D.p + D.q) → 𝓞 E) →+ ZMod (p ^ m), ∃ y, e y = φ)
    (hei : ∀ y, e y = 0 → ∃ y', y = (p ^ m) • y')
    (A : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A] [Algebra A Ω]
    [IsFractionRing A Ω] (x : Sp A ⟶ X) (hx : spMap (algebraMap A Ω) ≫ x = ξ)
    (hsub : ∀ q : Cpt ξ, q.1 ∈ Set.range x → ∀ a, algebraMap A Ω a ∈ regAt ξ q) :
    ∃ Dc : HTChart A Ω (cmConj E) p m (D.p + D.q) (Module.Dual Ω Li), Dc.e = e ∧
      (∀ a w, Dc.ρΩ a w = w ∘ₗ ρ (H.bar a)) ∧
      (∀ w, w ∈ Dc.om ↔ ∀ q : Cpt ξ, q.1 ∈ Set.range x → w ∈ M.omLat q) ∧
      (∀ q : Cpt ξ, q.1 ∈ Set.range x →
        M.omLat q = Submodule.span (regAt ξ q) (Dc.om : Set (Module.Dual Ω Li))) ∧
      (∀ q : Cpt ξ, q.1 ∈ Set.range x → ∀ z w', M.IsHTAt t.PP.L (p ^ m) (ev (∑ k, z k • u k)) q w' ↔
        ∃ v ∈ M.omLat q, w' = Dc.h z + (p ^ m) • v) ∧
      ∀ κ : A, PointHT → IsCp p (algebraMap A Ω κ) → Dc.HasTestPoints κ := by sorry
