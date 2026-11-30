-- Prove2me | Theorems.hex_88.hex_ea.Thm_GlobalTheory_CrossOrbit_ind_inl
-- name    : GlobalTheory.CrossOrbit.ind_inl
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:05:23.242512+00:00
-- url     : https://prove2.me/theorems/88ea3865-5039-47c5-92bb-7019d00ab659
-- title:
--   Cross Orbit: ind inl
-- statement:
--   The Cross Orbit construction uses the ind inl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsVirtualCharacterSemidirectOrbitCrossTerms.lean#L163-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsVirtualCharacterSemidirectOrbitCrossTerms.lean#L163-L188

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

theorem GlobalTheory.CrossOrbit.ind_inl (φ : Γ →* MulAut G) [Fintype G] [Fintype Γ] (c : G → ℂ)
    (hc : ∀ g x : G, c (x⁻¹ * g * x) = c g) (g : G) :
    ind (inl : G →* G ⋊[φ] Γ).range (fun n => c ((inlEquiv φ).symm n)) (inl g) =
      ∑ u : Γ, c (φ u⁻¹ g) := by sorry
