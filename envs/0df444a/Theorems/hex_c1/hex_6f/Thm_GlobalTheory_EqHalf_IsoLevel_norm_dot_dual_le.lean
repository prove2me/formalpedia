-- Prove2me | Theorems.hex_c1.hex_6f.Thm_GlobalTheory_EqHalf_IsoLevel_norm_dot_dual_le
-- name    : GlobalTheory.EqHalf.IsoLevel.norm_dot_dual_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T01:48:23.278623+00:00
-- url     : https://prove2.me/theorems/c16fe6ad-859f-5997-ac7c-50dd4893c461
-- title:
--   Iso Level: norm dot dual le
-- statement:
--   The Iso Level construction uses the norm dot dual le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalHeightPrimeVanishing.lean#L121-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalHeightPrimeVanishing.lean#L121-L178

import Mathlib
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_0e.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AwayAgree
import Definitions.hex_38.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NatCastNeZeroG
import Definitions.hex_21.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNonarchimedeanW
import Definitions.hex_df.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatMatTransposeMulGram
import Definitions.hex_73.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LengthLetters
import Definitions.hex_dd.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsogenyResultOfHodgeTateKernel
import Definitions.hex_e5.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralityResult
import Definitions.hex_40.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateKernelAtPoint
import Definitions.hex_b8.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteNormEqDrViaPower
import Definitions.hex_51.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentVectorsUniversalBasis
import Definitions.hex_8d.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TangentSectionsOnNormalModel
import Definitions.hex_a2.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LieEigenspaceFrameCoordinatesComp
import Definitions.hex_b6.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UniqueIntegralLiftNormPInverse
import Definitions.hex_e5.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalHeightPrimeVanishing
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_2c.hex_a8.Thm_GlobalTheory_ArcPull_IsArc_baseChange
import Theorems.hex_1d.hex_13.Thm_GlobalTheory_CompHt_FormalChar_LimOf_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_e9.hex_39.Thm_GlobalTheory_FamSiegel_baseChange
import Theorems.hex_d0.hex_83.Thm_GlobalTheory_FlagEmb_LeftInv_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_c6.hex_bb.Thm_GlobalTheory_GtBaseChange_HasWeight_baseChange
import Theorems.hex_b2.hex_5e.Thm_GlobalTheory_HTMap_Val_map
import Theorems.hex_c8.hex_04.Thm_GlobalTheory_HilbertSamuel_Data_IntegralBound_baseChange
import Theorems.hex_7f.hex_bd.Thm_GlobalTheory_HilbertSamuel_Geo_Positivity_baseChange
import Theorems.hex_ba.hex_1d.Thm_GlobalTheory_IsBicharacter_baseChange
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_f4.hex_9c.Thm_GlobalTheory_IsPerfectBicharacter_baseChange
import Theorems.hex_d6.hex_99.Thm_GlobalTheory_IsQuasiRegularSeq_baseChange
import Theorems.hex_57.hex_89.Thm_GlobalTheory_IsSymplecticBasis_baseChange
import Theorems.hex_18.hex_bc.Thm_GlobalTheory_KerPow_LocGen_baseChange
import Theorems.hex_96.hex_02.Thm_GlobalTheory_KeyFam_GeomInt_baseChange
import Theorems.hex_8b.hex_67.Thm_GlobalTheory_KeyRoot_IsValAt_map
import Theorems.hex_c2.hex_f3.Thm_GlobalTheory_KeyRoot_IsVal_map
import Theorems.hex_4d.hex_64.Thm_GlobalTheory_KnownTwist_IsTranslate_baseChange
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_fd.hex_91.Thm_GlobalTheory_PolSpread_GrpModel_baseChange
import Theorems.hex_61.hex_8a.Thm_GlobalTheory_PureType_IsHomFamily_baseChange
import Theorems.hex_2c.hex_d9.Thm_GlobalTheory_Reg_Reframe_baseChange
import Theorems.hex_a3.hex_ac.Thm_GlobalTheory_SegreCoord_Loc_baseChange
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_UnipotentInvariant_BiInvariant_transpose
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_6f.hex_ce.Thm_GlobalTheory_ZM_Coord_baseChange
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ArInt GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.VertForm GlobalTheory.TrivFlag GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.TrueCx GlobalTheory.ConstLat
open scoped Classical
open GlobalTheory.EqHalf
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EqHalf GlobalTheory.EqHalf.IsoLevel
open scoped TensorProduct Matrix
variable {p : ℕ} [Fact p.Prime] {T : Type} [AddCommGroup T] [Module ℤ_[p] T] {N : ℕ}
variable [Algebra ℤ_[p] ℂ_[p]]

theorem GlobalTheory.EqHalf.IsoLevel.norm_dot_dual_le (hf : ∀ x : ℤ_[p], ‖algebraMap ℤ_[p] ℂ_[p] x‖ ≤ 1) (e : LinearMap.BilinForm ℤ_[p] T)
    (s : Module.Basis (Fin N) ℤ_[p] T) (hG : IsUnit (Matrix.of fun m m' => e (s m) (s m')).det) {u : ℤ_[p]ˣ}
    {B J : Matrix (Fin N) (Fin N) ℤ} (hBJ : B.transpose * J = 1) {n : ℕ}
    (h : ∀ m m', (p : ℤ_[p]) ^ n ∣ e (s m) (s m') - u * (B m m' : ℤ_[p]))
    {b b' : ℂ_[p] ⊗[ℤ_[p]] T} (hbb : e.baseChange ℂ_[p] b b' = 0) {β β' : Fin N → ℂ_[p]} (hβ : ∀ m, ‖β m‖ ≤ 1)
    (hβ' : ∀ m, ‖β' m‖ ≤ 1) {r : ℝ} (hr1 : r ≤ 1) (hr : ‖(p : ℂ_[p])‖ ^ n ≤ r)
    (hγ : ∀ m, ‖β m - e.baseChange ℂ_[p] b (1 ⊗ₜ s m)‖ ≤ r) (hγ' : ∀ m, ‖β' m - e.baseChange ℂ_[p] b' (1 ⊗ₜ s m)‖ ≤ r) :
    ‖β ⬝ᵥ (J.map (Int.castRingHom ℂ_[p]) *ᵥ β')‖ ≤ r := by sorry
