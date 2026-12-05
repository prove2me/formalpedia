-- Prove2me | Theorems.hex_52.hex_ec.Thm_GlobalTheory_TeichImage_mem_range_of_pow_eq
-- name    : GlobalTheory.TeichImage.mem_range_of_pow_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:40:14.46387+00:00
-- url     : https://prove2.me/theorems/52ec0df5-abf7-51a6-a102-c06b6669819a
-- title:
--   Teich Image: mem range of pow eq
-- statement:
--   The Teich Image construction uses the mem range of pow eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MemRangeWittAlgClosureOfBoundedRingHom.lean#L21-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MemRangeWittAlgClosureOfBoundedRingHom.lean#L21-L30

import Mathlib
import Definitions.hex_9a.hex_b8.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceIffAdditiveMapsExist
import Definitions.hex_f4.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemRangeWittAlgClosureOfBoundedRingHom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.TeichImage
variable {p : ℕ} [hp : Fact p.Prime]

theorem GlobalTheory.TeichImage.mem_range_of_pow_eq {n : ℕ} (hn : 0 < n) {τ : ℂ_[p]} (hτ : τ ^ (p ^ n) = τ) :
    τ ∈ Set.range (Formalism.L2.G.Pend.wToC p) := by sorry
