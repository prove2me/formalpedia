-- Prove2me | Theorems.hex_8c.hex_9d.Thm_GlobalTheory_FixedRoots_mem_of_forall_ringEquiv_fixed
-- name    : GlobalTheory.FixedRoots.mem_of_forall_ringEquiv_fixed
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-24T13:31:40.634988+00:00
-- url     : https://prove2.me/theorems/8c9db56b-3db1-41cd-98ea-ff694314d0fd
-- title:
--   Fixed Roots: mem of forall ring Equiv fixed
-- statement:
--   The Fixed Roots construction uses the mem of forall ring Equiv fixed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MemOfForallRingEquivFixed.lean#L20-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MemOfForallRingEquivFixed.lean#L20-L40

import Mathlib
import Definitions.hex_f8.hex_13.Def_Formalism_PadicSubsetSums_StableGradedCounts_FixedByAutomorphismInField
import Definitions.hex_37.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsRingEquivAddOne
import Definitions.hex_c2.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemOfForallRingEquivFixed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.FixedRoots

theorem GlobalTheory.FixedRoots.mem_of_forall_ringEquiv_fixed {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω]
    (k : Subfield Ω) (c : Ω) (hfix : ∀ σ : Ω ≃+* Ω, (∀ a ∈ k, σ a = a) → σ c = c) : c ∈ k := by sorry
