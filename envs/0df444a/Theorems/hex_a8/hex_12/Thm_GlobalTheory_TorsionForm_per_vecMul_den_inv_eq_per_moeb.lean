-- Prove2me | Theorems.hex_a8.hex_12.Thm_GlobalTheory_TorsionForm_per_vecMul_den_inv_eq_per_moeb
-- name    : GlobalTheory.TorsionForm.per_vecMul_den_inv_eq_per_moeb
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:47:44.613047+00:00
-- url     : https://prove2.me/theorems/a812e71b-9c91-4ada-b6da-50436c489984
-- title:
--   Torsion Form: per vec Mul den inv eq per moeb
-- statement:
--   The Torsion Form construction uses the per vec Mul den inv eq per moeb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodVectorMoebiusTransform.lean#L32-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodVectorMoebiusTransform.lean#L32-L42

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

theorem GlobalTheory.TorsionForm.per_vecMul_den_inv_eq_per_moeb {g : ℕ} (γ : Sp g) (T : Matrix (Fin g) (Fin g) ℂ)
    (x : Fl g) (hu : IsUnit (den γ T)) :
    per T x ᵥ* (den γ T)⁻¹ = per (moeb γ T) (x ᵥ* (γ⁻¹).mat) := by sorry
