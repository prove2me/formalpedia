-- Prove2me | Theorems.hex_6d.hex_3c.Thm_GlobalTheory_TensSpanIrr_stable_of_range
-- name    : GlobalTheory.TensSpanIrr.stable_of_range
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T17:03:18.438483+00:00
-- url     : https://prove2.me/theorems/6d3c026a-c2ba-58f9-86c9-10f4cfab36b7
-- title:
--   Tens Span Irr: stable of range
-- statement:
--   The Tens Span Irr construction uses the stable of range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IrreducibleTensorInvariantSubspace.lean#L34-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IrreducibleTensorInvariantSubspace.lean#L34-L110

import Mathlib
import Definitions.hex_10.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TprodMemTensSpan
import Definitions.hex_c2.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorIrreducibleModules
import Definitions.hex_0f.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleTensorInvariantSubspace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.TensSpanIrr
open GlobalTheory.RealLift GlobalTheory.KFixIrr
variable {ι : Type} [Fintype ι] [DecidableEq ι] {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.TensSpanIrr.stable_of_range (H : ι → Submodule ℂ V) (w : ι) [FiniteDimensional ℂ (H w)] [Nontrivial (H w)]
    {Z : Type} (A : Z → Module.End ℂ V) (hA : ∀ z, ∀ v ∈ H w, A z v ∈ H w)
    (hirr : ∀ N : Submodule ℂ V, N ≤ H w → (∀ z, ∀ v ∈ N, A z v ∈ N) → N = ⊥ ∨ N = H w)
    (N : Submodule ℂ (⨂[ℂ] _ : ι, V)) (hle : N ≤ tensSpan H)
    (hN : ∀ z, ∀ T ∈ N, atPl (V := fun _ : ι => V) w (A z) T ∈ N)
    (F : Module.End ℂ V) (hF : ∀ v, F v ∈ H w) :
    ∀ y ∈ N, atPl (V := fun _ : ι => V) w F y ∈ N := by sorry
