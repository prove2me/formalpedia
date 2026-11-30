-- Prove2me | Theorems.hex_58.hex_bf.Thm_GlobalTheory_SBVanish_mem_of_sep
-- name    : GlobalTheory.SBVanish.mem_of_sep
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:01:59.958162+00:00
-- url     : https://prove2.me/theorems/58bf7ce1-d4fc-4e50-9ea3-81aaaa93f547
-- title:
--   SBVanish: mem of sep
-- statement:
--   The SBVanish construction uses the mem of sep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzSupportVanishingIdeal.lean#L9-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzSupportVanishingIdeal.lean#L9-L40

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_0d.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchwartzBruhatMatrixTranslationModulationIrreduc
import Definitions.hex_f9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzSupportVanishingIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel
open scoped Matrix Topology
open GlobalTheory GlobalTheory.SBVanish

theorem GlobalTheory.SBVanish.mem_of_sep {G β : Type} [AddCommGroup G] (e : β → G → ℂ) (B : Set β)
    (he : ∀ b t u, e b (t + u) = e b t * e b u) (S W : Submodule ℂ (G → ℂ))
    (hS : ∀ f ∈ S, ∀ b, (fun t => e b t * f t) ∈ S)
    (hW : ∀ f ∈ S, ∀ b ∈ B, (fun t => e b t * f t) - f ∈ W) (K : AddSubgroup G) (P : Finset G) :
    (∀ p ∈ P, ∃ b ∈ B, (∀ u ∈ K, e b u = 1) ∧ e b p ≠ 1) →
    ∀ f ∈ S, (∀ t, f t ≠ 0 → ∃ p ∈ P, ∃ u ∈ K, t = p + u) → f ∈ W := by sorry
