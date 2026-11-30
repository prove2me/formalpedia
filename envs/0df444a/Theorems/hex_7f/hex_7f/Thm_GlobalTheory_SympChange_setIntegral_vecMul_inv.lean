-- Prove2me | Theorems.hex_7f.hex_7f.Thm_GlobalTheory_SympChange_setIntegral_vecMul_inv
-- name    : GlobalTheory.SympChange.setIntegral_vecMul_inv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:11:34.543121+00:00
-- url     : https://prove2.me/theorems/7f7f7902-e50a-4090-b4a7-687b52a4a36a
-- title:
--   Symp Change: set Integral vec Mul inv
-- statement:
--   The Symp Change construction uses the set Integral vec Mul inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralSymplecticPreimageEq.lean#L43-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralSymplecticPreimageEq.lean#L43-L61

import Mathlib
import Definitions.hex_eb.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapApply
import Definitions.hex_1e.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralSymplecticPreimageEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped ContDiff
open GlobalTheory GlobalTheory.SympChange

theorem GlobalTheory.SympChange.setIntegral_vecMul_inv {g : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (γ : Sp g) (D : Set (Fl g)) (φ : Fl g → F) :
    ∫ x in (fun x : Fl g => x ᵥ* (γ⁻¹).mat) ⁻¹' D, φ (x ᵥ* (γ⁻¹).mat) = ∫ x in D, φ x := by sorry
