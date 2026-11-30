-- Prove2me | Theorems.hex_8f.hex_b4.Thm_GlobalTheory_T_integral_symplectic_preimage_eq
-- name    : GlobalTheory.T.integral_symplectic_preimage_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:27:39.781476+00:00
-- url     : https://prove2.me/theorems/8fb4ef09-da4c-491c-9781-e0d18691e0f6
-- title:
--   T: integral symplectic preimage eq
-- statement:
--   The T construction uses the integral symplectic preimage eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralSymplecticPreimageEqStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralSymplecticPreimageEqStatement.lean#L8-L9

import Mathlib
import Definitions.hex_1e.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralSymplecticPreimageEq
import Mathlib
import Definitions.hex_eb.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapApply
import Definitions.hex_e1.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralSymplecticPreimageEqStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.integral_symplectic_preimage_eq : ∀ {g : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (γ : Sp g) (D : Set (Fl g)) (φ : Fl g → F), ∫ x in (fun x : Fl g => x ᵥ* (γ⁻¹).mat) ⁻¹' D, φ (x ᵥ* (γ⁻¹).mat) = ∫ x in D, φ x := by sorry
