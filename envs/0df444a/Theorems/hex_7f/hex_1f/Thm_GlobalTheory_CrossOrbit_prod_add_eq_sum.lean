-- Prove2me | Theorems.hex_7f.hex_1f.Thm_GlobalTheory_CrossOrbit_prod_add_eq_sum
-- name    : GlobalTheory.CrossOrbit.prod_add_eq_sum
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:04:57.558226+00:00
-- url     : https://prove2.me/theorems/7f1f11c3-820d-589c-a11b-c625962adb83
-- title:
--   Cross Orbit: prod add eq sum
-- statement:
--   The Cross Orbit construction uses the prod add eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsVirtualCharacterSemidirectOrbitCrossTerms.lean#L27-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsVirtualCharacterSemidirectOrbitCrossTerms.lean#L27-L35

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
variable {G Γ : Type} [Group G] [Group Γ] [Fintype Γ]

theorem GlobalTheory.CrossOrbit.prod_add_eq_sum (φ : Γ →* MulAut G) (a b : G → ℂ) (g : G) :
    ∏ t : Γ, (a (φ t g) + b (φ t g)) = ∑ S : Finset Γ, crossTerm φ a b S g := by sorry
