-- Prove2me | Theorems.hex_71.hex_22.Thm_RootFieldNumerics_RF_FV_unique
-- name    : RootFieldNumerics.RF.FV.unique
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T06:17:27.563417+00:00
-- url     : https://prove2.me/theorems/71227f77-cfce-598c-bf76-66fbdc48a401
-- title:
--   FV: unique
-- statement:
--   The FV construction uses the unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/MemGenFibre.lean#L34-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/MemGenFibre.lean#L34-L42

import Definitions.hex_02.hex_79.Def_Development_WeilBound_CoreStatements_FlagImmersions_FibSandwich
import Definitions.hex_62.hex_53.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CmTypeExteriorLatticeComparison
import Definitions.hex_bc.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UniversalLieModelPullbackStatement
import Definitions.hex_5d.hex_46.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsCombTangentIffLinearSumStatement
import Definitions.hex_6d.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenFrameIffEigenspaceBasisStatement
import Definitions.hex_0c.hex_9a.Def_Development_WeilBound_CoreStatements_FlagImmersions_MemGenFibre
import Theorems.hex_a3.hex_e2.Thm_GlobalTheory_CM_Ell_HasPeriod_unique
import Theorems.hex_74.hex_c7.Thm_GlobalTheory_Cartier_SecMaps_unique
import Theorems.hex_65.hex_e0.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_unique
import Theorems.hex_d5.hex_7e.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FibreCurve_HasDeg_unique
import Theorems.hex_81.hex_3a.Thm_GlobalTheory_CompanionTheory_Ar_Flat_GagaC_ValAt_unique
import Theorems.hex_93.hex_d2.Thm_GlobalTheory_CompanionTheory_Ar_Flat_HodgeFr_coeff_of_span
import Theorems.hex_81.hex_72.Thm_GlobalTheory_CompanionTheory_Ar_Flat_HodgeFr_frame_change
import Theorems.hex_13.hex_ec.Thm_GlobalTheory_CompanionTheory_Ar_Flat_HodgeFr_spec_dual_comp
import Theorems.hex_58.hex_a7.Thm_GlobalTheory_CompanionTheory_Ar_Flat_OrderAt_unique
import Theorems.hex_20.hex_74.Thm_GlobalTheory_CompanionTheory_Ar_Flat_SameVec_unique
import Theorems.hex_d2.hex_b9.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_Extends_unique
import Theorems.hex_96.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_ValAt_unique
import Theorems.hex_c7.hex_93.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_unique
import Theorems.hex_c8.hex_33.Thm_GlobalTheory_CompanionTheory_Ar_ValAt_unique
import Theorems.hex_00.hex_d6.Thm_GlobalTheory_HasQExpansion_unique
import Theorems.hex_29.hex_46.Thm_GlobalTheory_IsHilbertPoly_unique
import Theorems.hex_66.hex_da.Thm_GlobalTheory_UU_CubWeil_unique
import Theorems.hex_27.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_unique
import Theorems.hex_d4.hex_31.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Flat_HodgeFr_spec_dual_comp__c182db6f57d0
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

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
open MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar.Flat.HodgeFr (spec_dual_comp spec_dual_comp' frame_change coeff_of_span)
noncomputable section
open RootFieldNumerics RootFieldNumerics.RF
open RootFieldNumerics.RF.FV
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X} {L : Type} [Field L]
  {z : Spec (CommRingCat.of L) ⟶ X}

theorem RootFieldNumerics.RF.FV.unique {a : Ω} {r s : L} (h : ValAt ξ z a r) (h' : ValAt ξ z a s) : r = s := by sorry
