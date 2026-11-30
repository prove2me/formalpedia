-- Prove2me | Theorems.hex_99.hex_52.Thm_GlobalTheory_T_mem_span_smul_of_smul_eq_zero_of_free
-- name    : GlobalTheory.T.mem_span_smul_of_smul_eq_zero_of_free
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:40:13.625141+00:00
-- url     : https://prove2.me/theorems/9952bcaf-6eb9-5576-a105-ad8b2aaa73c5
-- title:
--   T: mem span smul of smul eq zero of free
-- statement:
--   The T construction uses the mem span smul of smul eq zero of free property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KerSmulLeIdealSmulOfFreeStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KerSmulLeIdealSmulOfFreeStatement.lean#L7-L8

import Mathlib
import Definitions.hex_6a.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerSmulLeIdealSmulOfFree
import Mathlib
import Definitions.hex_93.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerSmulLeIdealSmulOfFreeStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.mem_span_smul_of_smul_eq_zero_of_free : ∀ (Λ : Type) [CommRing Λ] (t : Λ), (∀ x : Λ, t * x = 0 → x ∈ Ideal.span {t}) → ∀ (M : Type 1) [AddCommGroup M] [Module Λ M], Module.Free Λ M → ∀ m : M, t • m = 0 → m ∈ Ideal.span {t} • (⊤ : Submodule Λ M) := by sorry
