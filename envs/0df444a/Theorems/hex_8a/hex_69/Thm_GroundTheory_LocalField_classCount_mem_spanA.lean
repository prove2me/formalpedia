-- Prove2me | Theorems.hex_8a.hex_69.Thm_GroundTheory_LocalField_classCount_mem_spanA
-- name    : GroundTheory.LocalField.classCount_mem_spanA
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T03:31:48.711795+00:00
-- url     : https://prove2.me/theorems/8a698693-b8d1-4c28-98bd-e072dd951376
-- title:
--   Local Field: class Count mem span A
-- statement:
--   The Local Field construction uses the class Count mem span A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/BrauerInductionLocal.lean#L53-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/BrauerInductionLocal.lean#L53-L78

import Mathlib
import Definitions.hex_30.hex_f3.Def_GroundTheory_LocalFields_BrauerInductionSpan
import Definitions.hex_42.hex_63.Def_GroundTheory_LocalFields_BrauerInductionLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open Module Representation
open scoped Classical
universe u
variable {G : Type u} [Group G] [Fintype G]
variable {E : Subgroup G → Prop} (hE : ∀ K L : Subgroup G, E K → L ≤ K → E L)
  (hmono : ∀ K : Subgroup G, E K → ∀ χ : K → ℂ, IsIrrCharacter χ →
    ∃ (L : Subgroup K) (μ : L →* ℂˣ), χ = indLin L μ)
  (hcyc : ∀ s : G, E (Subgroup.zpowers s))
  {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (Nat.card G))
include hE hmono hcyc hζ

theorem GroundTheory.LocalField.classCount_mem_spanA (s : G) : classCount s ∈ spanA E ζ := by sorry
