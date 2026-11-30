-- Prove2me | Theorems.hex_82.hex_c9.Thm_GlobalTheory_CrossOrbit_cross_terms_induced
-- name    : GlobalTheory.CrossOrbit.cross_terms_induced
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:17:28.436305+00:00
-- url     : https://prove2.me/theorems/82c9368e-c234-5b9f-a217-597959146ed1
-- title:
--   Cross Orbit: cross terms induced
-- statement:
--   The Cross Orbit construction uses the cross terms induced property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsVirtualCharacterSemidirectOrbitCrossTerms.lean#L208-L254
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsVirtualCharacterSemidirectOrbitCrossTerms.lean#L208-L254

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_fb.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_VirtualCharactersMulComapConjIndLinear
import Definitions.hex_4b.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsVirtualCharacterSemidirectOrbitCrossTerms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical Pointwise
noncomputable section
open GlobalTheory GlobalTheory.CrossOrbit

theorem GlobalTheory.CrossOrbit.cross_terms_induced : ∀ (G Γ : Type) [Group G] [Finite G] [Group Γ] [Fintype Γ] (φ : Γ →* MulAut G) (s : Γ), (Nat.card Γ).Prime → s ≠ 1 → ∀ a b : G → ℂ, a ∈ Virt ℂ ℂ G → b ∈ Virt ℂ ℂ G → ∃ Z ∈ Virt ℂ ℂ (G ⋊[φ] Γ), (∀ g, Z (inl g) = ∏ t : Γ, (a (φ t g) + b (φ t g)) - ∏ t : Γ, a (φ t g) - ∏ t : Γ, b (φ t g)) ∧ ∀ δ, Z (inl δ * inr s) = 0 := by sorry
