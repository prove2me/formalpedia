-- Prove2me | Theorems.hex_7e.hex_a5.Thm_GlobalTheory_CrossOrbit_virt_crossTerm
-- name    : GlobalTheory.CrossOrbit.virt_crossTerm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:11:48.220536+00:00
-- url     : https://prove2.me/theorems/7ea53564-6739-4b1f-b6b4-cae536034622
-- title:
--   Cross Orbit: virt cross Term
-- statement:
--   The Cross Orbit construction uses the virt cross Term property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsVirtualCharacterSemidirectOrbitCrossTerms.lean#L194-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsVirtualCharacterSemidirectOrbitCrossTerms.lean#L194-L206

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

theorem GlobalTheory.CrossOrbit.virt_crossTerm {G Γ : Type} [Group G] [Group Γ] [Fintype Γ] [Finite G] (φ : Γ →* MulAut G)
    {a b : G → ℂ} (ha : a ∈ Virt ℂ ℂ G) (hb : b ∈ Virt ℂ ℂ G) (S : Finset Γ) :
    crossTerm φ a b S ∈ Virt ℂ ℂ G := by sorry
