-- Prove2me | Theorems.hex_d9.hex_5f.Thm_GlobalTheory_BranchTop_mem_subQ
-- name    : GlobalTheory.BranchTop.mem_subQ
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T19:21:28.95932+00:00
-- url     : https://prove2.me/theorems/d95fa1ac-040b-5bed-b61a-8d2cdc99db1e
-- title:
--   Branch Top: mem sub Q
-- statement:
--   The Branch Top construction uses the mem sub Q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieCommutatorActionInvariant.lean#L130-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieCommutatorActionInvariant.lean#L130-L132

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

theorem GlobalTheory.BranchTop.mem_subQ (act : ι → Mat R S →ₗ[ℂ] Module.End ℂ V) (Q : Mat R S → Prop) (M : Submodule ℂ V)
    (v : V) : v ∈ subQ act Q M ↔ v ∈ M ∧ ∀ w X, Q X → act w X v ∈ M := by sorry
