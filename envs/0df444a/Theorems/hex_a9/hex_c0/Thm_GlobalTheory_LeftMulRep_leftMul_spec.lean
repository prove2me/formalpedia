-- Prove2me | Theorems.hex_a9.hex_c0.Thm_GlobalTheory_LeftMulRep_leftMul_spec
-- name    : GlobalTheory.LeftMulRep.leftMul_spec
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:43:19.967693+00:00
-- url     : https://prove2.me/theorems/a9c0dbcb-f53e-5502-b10d-3cc3a00bab67
-- title:
--   Left Mul Rep: left Mul spec
-- statement:
--   The Left Mul Rep construction uses the left Mul spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeftMulUnitaryRepresentation.lean#L25-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeftMulUnitaryRepresentation.lean#L25-L63

import Mathlib
import Definitions.hex_59.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToEndDApply
import Definitions.hex_02.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeftMulUnitaryRepresentation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LocFinIso
open GlobalTheory GlobalTheory.LeftMulRep
open Matrix

theorem GlobalTheory.LeftMulRep.leftMul_spec :
  ∀ (G : Type) [Group G] [TopologicalSpace G] (K : Set G) (m : ℕ) (A : G → Matrix (Fin m) (Fin m) ℂ), A 1 = 1 → (∀ k ∈ K, ∀ k' ∈ K, A (k * k') = A k * A k') → (∀ k ∈ K, A k ∈ Matrix.unitaryGroup (Fin m) ℂ) → ContinuousOn A K → leftMul A 1 = 1 ∧ (∀ k ∈ K, ∀ k' ∈ K, leftMul A (k * k') = leftMul A k * leftMul A k') ∧ (∀ k ∈ K, ∀ v, ‖leftMul A k v‖ = ‖v‖) ∧ ∀ v, ContinuousOn (fun k => leftMul A k v) K := by sorry
