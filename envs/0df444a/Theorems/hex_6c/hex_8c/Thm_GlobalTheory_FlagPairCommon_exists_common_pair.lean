-- Prove2me | Theorems.hex_6c.hex_8c.Thm_GlobalTheory_FlagPairCommon_exists_common_pair
-- name    : GlobalTheory.FlagPairCommon.exists_common_pair
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-17T22:41:17.694482+00:00
-- url     : https://prove2.me/theorems/6c8ca920-258b-55ff-9838-569238e1ef04
-- title:
--   Flag Pair Common: exists common pair
-- statement:
--   The Flag Pair Common construction uses the exists common pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericIsoFlagPairSubbundleCompat.lean#L163-L236
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericIsoFlagPairSubbundleCompat.lean#L163-L236

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_47.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Adj
import Definitions.hex_df.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalModelTrivializingBlowup
import Definitions.hex_4c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjacentPullPull
import Definitions.hex_e4.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalModelNonvanishingWeights
import Definitions.hex_b2.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VectorBundleMapDeterminedGeneric
import Definitions.hex_a7.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSectionOfIsIsoRestrict
import Definitions.hex_ac.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericIsoFlagPairSubbundleCompat
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_85.hex_7f.Thm_GlobalTheory_Adelic_LinSys_comp_str
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_04.hex_a9.Thm_GlobalTheory_TwistTop_Refines_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_75.hex_4e.Thm_GlobalTheory_ZM_Amp_comp_str
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains
open GlobalTheory.VB (IsVB IsSubbundle)
open GlobalTheory.FlagChain (Le)
open GlobalTheory GlobalTheory.FlagPairCommon
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem GlobalTheory.FlagPairCommon.exists_common_pair : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (p : ℕ) [Fact p.Prime] [CharZero O] [CharP (ResidueField O) p] (B : GlobalTheory.Vert.Model O), GlobalTheory.IsNormalScheme B.X → ∀ (E E' : B.X.Modules) (φ : B.GenIso E E') (r : ℕ) (P : GlobalTheory.Vert.Model.FlagPair φ r) (n : ℕ) (hn : n + 1 < r) (H H' : B.X.Modules) (κ : H ⟶ E) (κ' : H' ⟶ E') (ψ : B.GenIso H H'), GlobalTheory.VB.IsSubbundle κ → GlobalTheory.VB.IsSubbundle κ' → GlobalTheory.VB.IsVB H (n + 1) → GlobalTheory.VB.IsVB H' (n + 1) → ψ.hom ≫ B.genRes.map κ' = B.genRes.map κ ≫ φ.hom → GlobalTheory.FlagChain.Le κ (P.fl.ι ⟨n + 2, by omega⟩) → GlobalTheory.FlagChain.Le κ' (P.fl'.ι ⟨n + 2, by omega⟩) → ∃ (B₁ : GlobalTheory.Vert.Model O) (f : GlobalTheory.Vert.Model.Hom B₁ B) (K K' : B₁.X.Modules) (μ : K ⟶ (Scheme.Modules.pullback f.f).obj E) (μ' : K' ⟶ (Scheme.Modules.pullback f.f).obj E') (χ : B₁.GenIso K K'), GlobalTheory.IsNormalScheme B₁.X ∧ f.relDim = 0 ∧ GlobalTheory.VB.IsSubbundle μ ∧ GlobalTheory.VB.IsSubbundle μ' ∧ GlobalTheory.VB.IsVB K n ∧ GlobalTheory.VB.IsVB K' n ∧ χ.hom ≫ B₁.genRes.map μ' = B₁.genRes.map μ ≫ (φ.pull f.comp_str).hom ∧ GlobalTheory.FlagChain.Le μ ((Scheme.Modules.pullback f.f).map (P.fl.ι ⟨n + 1, by omega⟩)) ∧ GlobalTheory.FlagChain.Le μ' ((Scheme.Modules.pullback f.f).map (P.fl'.ι ⟨n + 1, by omega⟩)) ∧ GlobalTheory.FlagChain.Le μ ((Scheme.Modules.pullback f.f).map κ) ∧ GlobalTheory.FlagChain.Le μ' ((Scheme.Modules.pullback f.f).map κ') := by sorry
