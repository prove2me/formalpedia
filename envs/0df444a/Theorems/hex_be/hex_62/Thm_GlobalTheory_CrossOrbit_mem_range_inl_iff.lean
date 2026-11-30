-- Prove2me | Theorems.hex_be.hex_62.Thm_GlobalTheory_CrossOrbit_mem_range_inl_iff
-- name    : GlobalTheory.CrossOrbit.mem_range_inl_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:05:02.374981+00:00
-- url     : https://prove2.me/theorems/be623d72-99b2-540e-a8f8-f407cfb98932
-- title:
--   Cross Orbit: mem range inl iff
-- statement:
--   The Cross Orbit construction uses the mem range inl iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsVirtualCharacterSemidirectOrbitCrossTerms.lean#L117-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsVirtualCharacterSemidirectOrbitCrossTerms.lean#L117-L119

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
variable {G Γ : Type} [Group G] [Group Γ]

theorem GlobalTheory.CrossOrbit.mem_range_inl_iff (φ : Γ →* MulAut G) (y : G ⋊[φ] Γ) :
    y ∈ (inl : G →* G ⋊[φ] Γ).range ↔ y.right = 1 := by sorry
