-- Prove2me | Theorems.hex_6f.hex_81.Thm_GlobalTheory_K5_exists_int_poly_root_mod_p
-- name    : GlobalTheory.K5.exists_int_poly_root_mod_p
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:31:08.629647+00:00
-- url     : https://prove2.me/theorems/6f8125ba-4bb3-4484-b7e7-a854e1ce17a1
-- title:
--   K5: exists int poly root mod p
-- statement:
--   The K5 construction uses the exists int poly root mod p property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ResidueAlgebraicPolynomialDivisible.lean#L9-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ResidueAlgebraicPolynomialDivisible.lean#L9-L70

import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_c4.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CompletedLaurentIsDVRStatement
import Definitions.hex_df.hex_08.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ResidueAlgebraicPolynomialDivisible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5 Polynomial
open scoped NNReal
open GlobalTheory GlobalTheory.K5

theorem GlobalTheory.K5.exists_int_poly_root_mod_p : ∀ (p : ℕ) [Fact p.Prime] (Ωl : Type) [Field Ωl] [Algebra (O0 p) Ωl], IsClo p Ωl → ∀ (v : Valuation Ωl ℝ≥0), (∀ x : Ωl, v x ≤ 1 ↔ IsInt p x) → v (p : Ωl) < 1 → ∀ (y : Ωl) (b : O0 p), IsAlgebraic ℤ y → v y ≤ 1 → v (y - algebraMap (O0 p) Ωl b) < 1 → ∃ P : ℤ[X], P.map (Int.castRingHom (ZMod p)) ≠ 0 ∧ (p : O0 p) ∣ aeval b P := by sorry
