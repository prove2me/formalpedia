-- Prove2me | Theorems.hex_5b.hex_2a.Thm_GlobalTheory_ShFam_StalkSpread_exists_affine_isMap
-- name    : GlobalTheory.ShFam.StalkSpread.exists_affine_isMap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:01:03.604904+00:00
-- url     : https://prove2.me/theorems/5b2abd8a-de49-5e27-9c46-b2521e20653f
-- title:
--   Stalk Spread: exists affine is Map
-- statement:
--   The Stalk Spread construction uses the exists affine is Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsAffineOpenSpreadStalkLieEigenspaceFrame.lean#L25-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsAffineOpenSpreadStalkLieEigenspaceFrame.lean#L25-L83

import Mathlib
import Definitions.hex_2d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLieBase
import Definitions.hex_59.hex_01.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DualGramInterpGram
import Definitions.hex_84.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqOfConjEqOne
import Definitions.hex_23.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffineEigenframeFlag
import Definitions.hex_77.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffineOpenSpreadStalkLieEigenspaceFrame
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res
import Theorems.hex_c2.hex_94.Thm_GlobalTheory_Algebraise_res_res
import Theorems.hex_2a.hex_5b.Thm_GlobalTheory_AmpleNear_res_res
import Theorems.hex_d8.hex_aa.Thm_GlobalTheory_ConstThickening_res_res
import Theorems.hex_e6.hex_52.Thm_GlobalTheory_EpsCocycle_res_res
import Theorems.hex_84.hex_43.Thm_GlobalTheory_FinAffineCharts_res_res
import Theorems.hex_2c.hex_04.Thm_GlobalTheory_Frames_FramedBaseChange_spMap_comp_spMap
import Theorems.hex_3f.hex_21.Thm_GlobalTheory_GenScheme_res_res
import Theorems.hex_4c.hex_e7.Thm_GlobalTheory_KS_Exist_res_res
import Theorems.hex_19.hex_89.Thm_GlobalTheory_KS_GlueDer_res_res
import Theorems.hex_63.hex_a7.Thm_GlobalTheory_LieLocFrame_res_res
import Theorems.hex_34.hex_5f.Thm_GlobalTheory_LieLocFrame_res_sum
import Theorems.hex_05.hex_e9.Thm_GlobalTheory_LocDerExt_res_res
import Theorems.hex_1d.hex_2d.Thm_GlobalTheory_NeutralLevel_spMap_comp_spMap
import Theorems.hex_86.hex_da.Thm_GlobalTheory_PrimeSection_res_res
import Theorems.hex_95.hex_b0.Thm_GlobalTheory_QCoh_res_res
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res
import Theorems.hex_47.hex_d2.Thm_GlobalTheory_SS_HtForm_res_res
import Theorems.hex_52.hex_48.Thm_GlobalTheory_SS_OrdProd_JacEq_res
import Theorems.hex_ed.hex_35.Thm_GlobalTheory_SameZeroScheme_res_res
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_c2.hex_0a.Thm_GlobalTheory_SqZero_res_res
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_55.hex_be.Thm_GlobalTheory_ZH_GlueTheta_res_res
import Theorems.hex_3e.hex_95.Thm_GlobalTheory_ZH_MultInt_spMap_comp_spMap
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_6c.hex_82.Thm_GlobalTheory_ZM_SiegelArithFamily_spMap_comp_spMap
import Theorems.hex_3f.hex_70.Thm_GlobalTheory_spMap_comp_spMap
import Theorems.hex_a6.hex_b6.Thm_ReciprocityTheory_ChartRestriction_G_Chart_res_res
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_d3.hex_9a.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_res_res

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.LieBase
open GlobalTheory GlobalTheory.Cartier GlobalTheory.CxPts
open scoped Topology
open ReciprocityTheory.L2DbarEstimates (V)
set_option autoImplicit false
noncomputable section
open CategoryTheory.Limits
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.StalkSpread
open GlobalTheory.LieLocFrame (res res_sum res_res)
open ReciprocityTheory.ChartRestriction.G.PullbackSections (spMap_comp_spMap)
open scoped CategoryTheory.MonObj
attribute [local instance] Over.cartesianMonoidalCategory

theorem GlobalTheory.ShFam.StalkSpread.exists_affine_isMap : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Z : Model Xo c β) (F : Type) [Field F] (X : Var F) (j : X.X ⟶ gen Z) (z : X.X) (φz : c.F →+* X.X.presheaf.stalk z) (fz : EigFrame Z φz (stalkPt X z ≫ j ≫ genι Z)) (W₀ : X.X.Opens), z ∈ W₀ → stalkPt X z ≫ j ≫ genStr Z = spMap φz → ∃ (W : X.X.Opens) (hW : IsAffineOpen W) (φ : c.F →+* Γ(X.X, W)) (fW : EigFrame Z φ (((show Sp Γ(X.X, W) ⟶ X.X from hW.fromSpec) ≫ j) ≫ genι Z)) (hz : z ∈ W), W ≤ W₀ ∧ ((show Sp Γ(X.X, W) ⟶ X.X from hW.fromSpec) ≫ j) ≫ genStr Z = spMap φ ∧ fW.IsMap (X.X.presheaf.germ W z hz).hom fz := by sorry
