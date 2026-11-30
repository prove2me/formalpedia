-- Prove2me | Theorems.hex_d9.hex_e6.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_relIndex_inf_eq_of_mem_mul
-- name    : GlobalTheory.CompanionTheory.Ar.Cmp.relIndex_inf_eq_of_mem_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T00:40:26.468309+00:00
-- url     : https://prove2.me/theorems/d9e63b22-e33d-4170-9e32-2bb15ed6533b
-- title:
--   Cmp: rel Index inf eq of mem mul
-- statement:
--   The Cmp construction uses the rel Index inf eq of mem mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AdelicProofs/RelIndexInfEqOfMemMul.lean#L8-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AdelicProofs/RelIndexInfEqOfMemMul.lean#L8-L45

import Mathlib
import Definitions.hex_68.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_RelIndexInfEqOfMemMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Filter Topology
open scoped Pointwise ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp

theorem GlobalTheory.CompanionTheory.Ar.Cmp.relIndex_inf_eq_of_mem_mul : ∀ (G : Type) [Group G] (Γ K₁ K₂ : Subgroup G),
    (∀ k ∈ K₂, ∃ γ ∈ Γ, ∃ k' ∈ K₁ ⊓ K₂, k = γ * k') →
      (K₁ ⊓ Γ).relIndex (K₂ ⊓ Γ) = K₁.relIndex K₂ := by sorry
