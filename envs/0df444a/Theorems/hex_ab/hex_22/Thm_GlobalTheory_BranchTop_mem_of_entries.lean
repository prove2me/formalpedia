-- Prove2me | Theorems.hex_ab.hex_22.Thm_GlobalTheory_BranchTop_mem_of_entries
-- name    : GlobalTheory.BranchTop.mem_of_entries
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T20:06:52.785275+00:00
-- url     : https://prove2.me/theorems/ab22b81e-4162-5355-973a-7f8c005e46a3
-- title:
--   Branch Top: mem of entries
-- statement:
--   The Branch Top construction uses the mem of entries property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieCommutatorActionInvariant.lean#L115-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieCommutatorActionInvariant.lean#L115-L124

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

theorem GlobalTheory.BranchTop.mem_of_entries (P : Submodule ℂ V) (f : Mat R S →ₗ[ℂ] Module.End ℂ V) (X : Mat R S) (v : V)
    (h : ∀ a b, X a b ≠ 0 → f (Eab a b) v ∈ P) : f X v ∈ P := by sorry
