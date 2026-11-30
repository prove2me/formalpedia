-- Prove2me | Theorems.hex_c1.hex_6c.Thm_P2M_GlobalTheory_TraceCasimir_det_smul_eq__1e45e3724d88
-- name    : P2M_GlobalTheory_TraceCasimir_det_smul_eq__1e45e3724d88
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:39:44.948714+00:00
-- url     : https://prove2.me/theorems/c16c3b13-16c3-5f77-a188-7be181b66d33
-- title:
--   P2 M Global Theory Trace Casimir det smul eq  1e45e3724d88: P2 M Global Theory Trace Casimir det smul eq  1e45e3724d88
-- statement:
--   The P2 M Global Theory Trace Casimir det smul eq  1e45e3724d88 construction uses the P2 M Global Theory Trace Casimir det smul eq  1e45e3724d88 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSeparabilityElementOfTraceNondegenerate.lean#L70-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSeparabilityElementOfTraceNondegenerate.lean#L70-L76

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
variable (hnd : ∀ x : A, (∀ y : A, LinearMap.trace ℤ A (LinearMap.mulLeft ℤ (x * y)) = 0) → x = 0)
include hnd

theorem P2M_GlobalTheory_TraceCasimir_det_smul_eq__1e45e3724d88 (u : A) : (gram b).det • u = ∑ l, trL (b l * u) • dualD b l := by sorry

alias «GlobalTheory».«TraceCasimir».«det_smul_eq'» := P2M_GlobalTheory_TraceCasimir_det_smul_eq__1e45e3724d88
