-- Prove2me | Theorems.hex_6f.hex_3f.Thm_GlobalTheory_TorsionForm_per_vecMul_symplectic_mat
-- name    : GlobalTheory.TorsionForm.per_vecMul_symplectic_mat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:46:52.212484+00:00
-- url     : https://prove2.me/theorems/6f3fd608-996a-4544-9f61-3f481b8c613c
-- title:
--   Torsion Form: per vec Mul symplectic mat
-- statement:
--   The Torsion Form construction uses the per vec Mul symplectic mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodVectorMoebiusTransform.lean#L11-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodVectorMoebiusTransform.lean#L11-L30

import Mathlib
import Definitions.hex_eb.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapApply
import Definitions.hex_68.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodVectorMoebiusTransform
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open Matrix MeasureTheory Set GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped ContDiff
open GlobalTheory GlobalTheory.TorsionForm

theorem GlobalTheory.TorsionForm.per_vecMul_symplectic_mat {g : ℕ} (γ : Sp g) (T : Matrix (Fin g) (Fin g) ℂ) (y : Fl g) :
    per T (y ᵥ* γ.mat) =
      (fun i => (y (Sum.inl i) : ℂ)) ᵥ*
        (γ.mat.toBlocks₁₁.map (fun t : ℝ => (t : ℂ)) * T +
          γ.mat.toBlocks₁₂.map (fun t : ℝ => (t : ℂ))) +
      (fun i => (y (Sum.inr i) : ℂ)) ᵥ* den γ T := by sorry
