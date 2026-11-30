-- Prove2me | Theorems.hex_c8.hex_14.Thm_GlobalTheory_TraceCasimir_trL_mul_dualD
-- name    : GlobalTheory.TraceCasimir.trL_mul_dualD
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:19:10.692784+00:00
-- url     : https://prove2.me/theorems/c8148263-2457-4051-9c71-7d711dee2e1b
-- title:
--   Trace Casimir: tr L mul dual D
-- statement:
--   The Trace Casimir construction uses the tr L mul dual D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSeparabilityElementOfTraceNondegenerate.lean#L29-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSeparabilityElementOfTraceNondegenerate.lean#L29-L31

import Mathlib
import Definitions.hex_85.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSeparabilityElementOfTraceNondegenerate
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
open GlobalTheory GlobalTheory.TraceCasimir
variable {A : Type} [Ring A] [Module.Free ℤ A] [Module.Finite ℤ A]
variable {n : ℕ} (b : Module.Basis (Fin n) ℤ A)

theorem GlobalTheory.TraceCasimir.trL_mul_dualD (u : A) (l : Fin n) :
    trL (u * dualD b l) = ∑ m, (gram b).adjugate m l * trL (u * b m) := by sorry
