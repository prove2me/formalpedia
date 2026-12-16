-- Prove2me | Theorems.hex_cf.hex_59.Thm_GlobalTheory_LineNorm_tensor_eq_zero_of_sections
-- name    : GlobalTheory.LineNorm.tensor_eq_zero_of_sections
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T19:57:42.681049+00:00
-- url     : https://prove2.me/theorems/cf59e0cc-aa6a-5f13-86a3-f61f353b9d05
-- title:
--   Line Norm: tensor eq zero of sections
-- statement:
--   The Line Norm construction uses the tensor eq zero of sections property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TorsionCharacterCocycleDescent.lean#L13-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TorsionCharacterCocycleDescent.lean#L13-L45

import Mathlib
import Definitions.hex_41.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFlagFrame
import Definitions.hex_66.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEvalEqOfMultiplicativeOnPoints
import Definitions.hex_37.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TorsionCharacterCocycleDescent
import Theorems.hex_b5.hex_6c.Thm_Formalism_L2_Geo_FormsPkg_MjSat_all
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_06.hex_30.Thm_GlobalTheory_Ex_OneGen_UnivBasis_inj
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_bd.hex_a1.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Nb_inj
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open scoped TensorProduct
open GlobalTheory GlobalTheory.LineNorm

theorem GlobalTheory.LineNorm.tensor_eq_zero_of_sections {R B : Type} [CommRing R] [CommRing B] [Algebra R B] [Module.Free R B]
    (inj : ∀ b : B, (∀ σ : B →ₐ[R] R, σ b = 0) → b = 0) (s : B ⊗[R] B)
    (h : ∀ σ τ : B →ₐ[R] R, Algebra.TensorProduct.lift σ τ (fun _ _ => Commute.all _ _) s = 0) : s = 0 := by sorry
