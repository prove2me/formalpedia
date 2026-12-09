-- Prove2me | Theorems.hex_a3.hex_6d.Thm_GlobalTheory_BdryUnit_det_sum_elim
-- name    : GlobalTheory.BdryUnit.det_sum_elim
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-09T18:02:43.426784+00:00
-- url     : https://prove2.me/theorems/a36dd669-fc32-54b4-8457-f47689177f66
-- title:
--   Bdry Unit: det sum elim
-- statement:
--   The Bdry Unit construction uses the det sum elim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantLengthOfReadingHorizontalSection.lean#L88-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantLengthOfReadingHorizontalSection.lean#L88-L110

import Mathlib
import Definitions.hex_38.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEigenBasisSameVec
import Definitions.hex_08.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FramesOnEqModel
import Definitions.hex_79.hex_61.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MemIffConjugateNotMem
import Definitions.hex_fa.hex_68.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ModelBaseTrivModels
import Definitions.hex_a9.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocalRingTrivSqZeroExt
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_70.hex_de.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsHorizontalGeneratorOfCharts_f0ad16e2bc421ec8
import Definitions.hex_25.hex_47.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactification_bcf75bfa1b1cbe2d
import Definitions.hex_dd.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantLengthOfReadingHorizontalSection
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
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
open GlobalTheory GlobalTheory.BdryUnit
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open scoped Matrix ComplexConjugate
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.BdryUnit.det_sum_elim {p q r : ℕ} (ε : Fin q ⊕ Fin p ≃ Fin r) (Γ : Matrix (Fin r) (Fin r) ℂ)
    (hΓ : (Γ.submatrix (ε ∘ Sum.inl) (ε ∘ Sum.inl)).det ≠ 0) (y : Fin q ⊕ Fin p → Fin r → ℂ)
    (A : Fin q ⊕ Fin p → Fin q → ℂ) (κ : ℂ)
    (h : ∀ k j, ∑ b, Γ (ε (.inl b)) (ε (.inl j)) * A k b = κ * ∑ m, y k m * Γ m (ε (.inl j))) :
    (Matrix.of fun k => Sum.elim (A k) fun b => y k (ε (.inr b))).det =
      κ ^ q * (Matrix.of fun k m => y k (ε m)).det := by sorry
