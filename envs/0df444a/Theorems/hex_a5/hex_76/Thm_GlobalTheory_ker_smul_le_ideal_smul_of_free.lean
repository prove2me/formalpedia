-- Prove2me | Theorems.hex_a5.hex_76.Thm_GlobalTheory_ker_smul_le_ideal_smul_of_free
-- name    : GlobalTheory.ker_smul_le_ideal_smul_of_free
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:29:36.917807+00:00
-- url     : https://prove2.me/theorems/a57648c0-48f0-4ac2-841d-30636f69c2ba
-- title:
--   Global Theory: ker smul le ideal smul of free
-- statement:
--   The Global Theory construction uses the ker smul le ideal smul of free property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KerSmulLeIdealSmulOfFree.lean#L7-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KerSmulLeIdealSmulOfFree.lean#L7-L26

import Mathlib
import Definitions.hex_6a.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerSmulLeIdealSmulOfFree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open scoped TensorProduct
open GlobalTheory

theorem GlobalTheory.ker_smul_le_ideal_smul_of_free : ∀ (Λ : Type) [CommRing Λ] (t : Λ), (∀ x : Λ, t * x = 0 → x ∈ Ideal.span {t}) → ∀ (M : Type 1) [AddCommGroup M] [Module Λ M], Module.Free Λ M → ∀ m : M, t • m = 0 → m ∈ Ideal.span {t} • (⊤ : Submodule Λ M) := by sorry
