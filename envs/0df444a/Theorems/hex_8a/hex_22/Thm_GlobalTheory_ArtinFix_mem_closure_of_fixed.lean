-- Prove2me | Theorems.hex_8a.hex_22.Thm_GlobalTheory_ArtinFix_mem_closure_of_fixed
-- name    : GlobalTheory.ArtinFix.mem_closure_of_fixed
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T00:40:16.722681+00:00
-- url     : https://prove2.me/theorems/8a226aa0-5383-496c-a896-e979fed2aa17
-- title:
--   Artin Fix: mem closure of fixed
-- statement:
--   The Artin Fix construction uses the mem closure of fixed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MemClosureOfFixed.lean#L69-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MemClosureOfFixed.lean#L69-L106

import Mathlib
import Definitions.hex_a3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiagMod
import Definitions.hex_a1.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemClosureOfFixed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ GlobalTheory.KZ.ES
open GlobalTheory GlobalTheory.ArtinFix
variable {K G : Type} [Field K] [Group G] (ρ : G →* RingAut K)
variable (Δ : Subgroup G)

theorem GlobalTheory.ArtinFix.mem_closure_of_fixed (K G : Type) [Field K] [Group G] (ρ : G →* RingAut K)
    (Δ : Subgroup G) (hN : Δ.Normal) (hfi : Δ.FiniteIndex) (Y : Set K) (f : K)
    (hY : ∀ y ∈ Y, ∀ δ ∈ Δ, ρ δ y = y) (hf : ∀ δ ∈ Δ, ρ δ f = f)
    (hfix : ∀ g : G, (∀ y ∈ Y, ρ g y = y) → ρ g f = f) :
    f ∈ Subfield.closure ({x | ∀ g : G, ρ g x = x} ∪ Y) := by sorry
