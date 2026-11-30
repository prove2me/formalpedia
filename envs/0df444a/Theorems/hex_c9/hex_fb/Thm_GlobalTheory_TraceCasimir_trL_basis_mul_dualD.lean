-- Prove2me | Theorems.hex_c9.hex_fb.Thm_GlobalTheory_TraceCasimir_trL_basis_mul_dualD
-- name    : GlobalTheory.TraceCasimir.trL_basis_mul_dualD
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:14:31.656354+00:00
-- url     : https://prove2.me/theorems/c9fbdfcb-506e-57e9-ae1e-72a17065b103
-- title:
--   Trace Casimir: tr L basis mul dual D
-- statement:
--   The Trace Casimir construction uses the tr L basis mul dual D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSeparabilityElementOfTraceNondegenerate.lean#L33-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSeparabilityElementOfTraceNondegenerate.lean#L33-L40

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

theorem GlobalTheory.TraceCasimir.trL_basis_mul_dualD (k l : Fin n) :
    trL (b k * dualD b l) = if k = l then (gram b).det else 0 := by sorry
