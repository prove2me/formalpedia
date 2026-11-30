-- Prove2me | Theorems.hex_a2.hex_eb.Thm_GlobalTheory_CrossOrbit_inlEquiv_symm_apply
-- name    : GlobalTheory.CrossOrbit.inlEquiv_symm_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:05:47.348138+00:00
-- url     : https://prove2.me/theorems/a2ebcb62-49ac-40bc-9691-b52058f94fd9
-- title:
--   Cross Orbit: inl Equiv symm apply
-- statement:
--   The Cross Orbit construction uses the inl Equiv symm apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsVirtualCharacterSemidirectOrbitCrossTerms.lean#L141-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsVirtualCharacterSemidirectOrbitCrossTerms.lean#L141-L147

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

theorem GlobalTheory.CrossOrbit.inlEquiv_symm_apply (φ : Γ →* MulAut G) (y : (inl : G →* G ⋊[φ] Γ).range) :
    (inlEquiv φ).symm y = (y : G ⋊[φ] Γ).left := by sorry
