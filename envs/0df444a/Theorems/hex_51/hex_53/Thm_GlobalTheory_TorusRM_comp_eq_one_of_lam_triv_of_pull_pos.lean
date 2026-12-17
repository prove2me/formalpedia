-- Prove2me | Theorems.hex_51.hex_53.Thm_GlobalTheory_TorusRM_comp_eq_one_of_lam_triv_of_pull_pos
-- name    : GlobalTheory.TorusRM.comp_eq_one_of_lam_triv_of_pull_pos
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:54:37.924301+00:00
-- url     : https://prove2.me/theorems/51535ea9-9ba6-5ecd-8183-59b2717a6c52
-- title:
--   Torus RM: comp eq one of lam triv of pull pos
-- statement:
--   The Torus RM construction uses the comp eq one of lam triv of pull pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineBundleEndoFactorPullback.lean#L46-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineBundleEndoFactorPullback.lean#L46-L61

import Mathlib
import Definitions.hex_be.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HilbertKodairaSpencer_8676c4eff2219fde
import Definitions.hex_1f.hex_d6.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsRapoportOfBasis_2953127d8fedddfd
import Definitions.hex_5f.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAHOfIsFactorAH
import Definitions.hex_2d.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizedAbelianIsogenyExistsStatement
import Definitions.hex_b2.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsogenyTorsionGeneratorPowerStatement
import Definitions.hex_c6.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionGeneratorCharTrivialStatement
import Definitions.hex_08.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMultiplierTrivializationStatement
import Definitions.hex_fb.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMultiplierIntegralImaginaryStatement
import Definitions.hex_d5.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleEndoFactorPullback
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_10.hex_45.Thm_GlobalTheory_AbDual_IsCorrForm_pull
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_d8.hex_02.Thm_GlobalTheory_KeyKa_KoszulEx_Resolves_ex
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_1b.hex_c4.Thm_GlobalTheory_SimilUnit_IsVal_pull
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_f4.hex_45.Thm_ReciprocityTheory_PGsh_IsIntegralMat_mulVec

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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj TensorProduct NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult GlobalTheory.TorusRM
open scoped nonZeroDivisors
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TorusRM
open GlobalTheory.CechPic GlobalTheory.RealMult.Elliptic

theorem GlobalTheory.TorusRM.comp_eq_one_of_lam_triv_of_pull_pos : ∀ (g : ℕ) (A : Over (Sp ℂ)) [GrpObj A], IsAbelianScheme A →
    ∀ (M : LB A.left) (u : HolUnif A M g) (Hm : Matrix (Fin g) (Fin g) ℂ) (χ : u.Λ → ℂ) (f : A ⟶ A),
    M.IsLB → IsFactorAH u Hm χ →
    ∀ (M' : LB A.left) (u' : HolUnif A M' g) (Hm' : Matrix (Fin g) (Fin g) ℂ) (χ' : u'.Λ → ℂ) (α : A ⟶ A),
    M'.IsLB → u'.IsAH Hm' χ' → IsMonHom α → LBIso (abelian₂ A M') ((abelian₂ A M).pull (lift (fst A A) (snd A A ≫ α)).left) →
    (∀ w, (∀ l ∈ u.Λ, ∃ n : ℤ, (w ⬝ᵥ Hm.mulVec (star l)).im = n) → u.ex w ≫ f = 1) →
    ∀ (T : Over (Sp ℂ)) (x : T ⟶ A), HasGen ((abelian₂ A M).pull (lift (fst A T) (snd A T ≫ x)).left) → x ≫ f = 1 := by sorry
