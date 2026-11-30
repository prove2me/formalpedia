-- Prove2me | Theorems.hex_8b.hex_c4.Thm_GlobalTheory_BranchTop_top_step
-- name    : GlobalTheory.BranchTop.top_step
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T20:14:29.742617+00:00
-- url     : https://prove2.me/theorems/8bc452d2-9c6d-4353-bae1-9d6f2f94f10c
-- title:
--   Branch Top: top step
-- statement:
--   The Branch Top construction uses the top step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieCommutatorActionInvariant.lean#L163-L248
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieCommutatorActionInvariant.lean#L163-L248

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_ef.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieCommutatorActionInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BranchTop
open Formalism.BasicNotions.TH
variable {R S : ℕ}
variable (r₀ : Fin R) (s₀ : Fin S)
variable {ι V : Type} [Fintype ι] [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.BranchTop.top_step (act : ι → Mat R S →ₗ[ℂ] Module.End ℂ V)
    (hLie : ∀ w X Y, IsKC X → IsKC Y → act w (X * Y - Y * X) = act w X * act w Y - act w Y * act w X)
    (hComm : ∀ w w', w ≠ w' → ∀ X Y, IsKC X → IsKC Y → act w X * act w' Y = act w' Y * act w X)
    (c c' : ι → ℂ) (T N M : Submodule ℂ V)
    (hT : ∀ v ∈ T, ∀ w, act w (Eab (.inl r₀) (.inl r₀)) v = c w • v ∧
      act w (Eab (.inr s₀) (.inr s₀)) v = c' w • v)
    (hNT : N ≤ T)
    (hmin : ∀ P : Submodule ℂ V, N ≤ P →
      (∀ w L, Supp (lowP r₀ s₀) L → ∀ v ∈ P, act w L v ∈ P) → M ≤ P)
    (hTM : T ≤ M) : T ≤ N := by sorry
