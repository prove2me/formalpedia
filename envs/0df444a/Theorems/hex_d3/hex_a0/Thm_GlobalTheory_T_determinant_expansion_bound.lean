-- Prove2me | Theorems.hex_d3.hex_a0.Thm_GlobalTheory_T_determinant_expansion_bound
-- name    : GlobalTheory.T.determinant_expansion_bound
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:18:25.282542+00:00
-- url     : https://prove2.me/theorems/d3a02a13-263f-47bc-93f2-3af7bb0f7553
-- title:
--   T: determinant expansion bound
-- statement:
--   The T construction uses the determinant expansion bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeterminantExpansionBoundStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeterminantExpansionBoundStatement.lean#L8-L9

import Mathlib
import Definitions.hex_23.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantExpansionBound
import Mathlib
import Definitions.hex_80.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExtFormAdjEqNegSecondForm
import Definitions.hex_93.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantExpansionBoundStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.HermFrame
open scoped ComplexOrder
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.determinant_expansion_bound : ∀ (n : ℕ) (J : Type) [Fintype J] (f : J → Fin n → (Fin n → ℂ) → (Fin n → ℂ) → ℂ) (π : J → Equiv.Perm (Fin n)) (G : Matrix (Fin n) (Fin n) ℂ) (K : ℝ), (∀ j k, GlobalTheory.HermFrame.IsSesq (f j k)) → G.PosSemidef → (∀ x y : Fin n → Fin n → ℂ, ‖∑ j, ∏ k, f j k (x k) (y (π j k))‖ ≤ K * ∏ k, (GlobalTheory.HermFrame.gnorm G (x k) * GlobalTheory.HermFrame.gnorm G (y k))) → ‖∑ s : Equiv.Perm (Fin n), ∑ t : Equiv.Perm (Fin n), (((Equiv.Perm.sign s * Equiv.Perm.sign t : ℤˣ) : ℤ) : ℂ) * ∑ j, ∏ k, f j k (Pi.single (s k) 1) (Pi.single (t (π j k)) 1)‖ ≤ (n.factorial : ℝ) ^ 2 * K * G.det.re := by sorry
