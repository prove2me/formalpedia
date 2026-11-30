-- Prove2me | Theorems.hex_6f.hex_70.Thm_P2M_GlobalTheory_norm_eval_Hom_le_sum_norm_coeff_of_norm_le_one_acb3da7d1abe
-- name    : P2M_GlobalTheory_norm_eval_Hom_le_sum_norm_coeff_of_norm_le_one_acb3da7d1abe
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:40:02.140532+00:00
-- url     : https://prove2.me/theorems/6f70e935-0bd2-4d58-941e-709476f001d7
-- title:
--   P2 M Global Theory norm eval Hom le sum norm coeff of norm le one acb3da7d1abe: P2 M Global Theory norm eval Hom le sum norm coeff of norm le one acb3da7d1abe
-- statement:
--   The P2 M Global Theory norm eval Hom le sum norm coeff of norm le one acb3da7d1abe construction uses the P2 M Global Theory norm eval Hom le sum norm coeff of norm le one acb3da7d1abe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormRootLeMaxOneSumNormCoeff.lean#L5-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormRootLeMaxOneSumNormCoeff.lean#L5-L15

import Mathlib
import Definitions.hex_2d.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormRootLeMaxOneSumNormCoeff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory

theorem P2M_GlobalTheory_norm_eval_Hom_le_sum_norm_coeff_of_norm_le_one_acb3da7d1abe {A K : Type} [CommRing A] [NormedField K]
    (ψ : A →+* K) {d : ℕ} (ζ : Fin d → K) (hζ : ∀ j, ‖ζ j‖ ≤ 1) (q : MvPolynomial (Fin d) A) :
    ‖MvPolynomial.eval₂Hom ψ ζ q‖ ≤ ∑ s ∈ q.support, ‖ψ (q.coeff s)‖ := by sorry

alias «GlobalTheory».«norm_eval₂Hom_le_sum_norm_coeff_of_norm_le_one» := P2M_GlobalTheory_norm_eval_Hom_le_sum_norm_coeff_of_norm_le_one_acb3da7d1abe
