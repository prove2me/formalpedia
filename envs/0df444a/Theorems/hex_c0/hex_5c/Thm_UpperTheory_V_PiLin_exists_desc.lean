-- Prove2me | Theorems.hex_c0.hex_5c.Thm_UpperTheory_V_PiLin_exists_desc
-- name    : UpperTheory.V.PiLin.exists_desc
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T02:29:09.000244+00:00
-- url     : https://prove2.me/theorems/c05c3609-d7f4-4e37-9569-c913d82ac009
-- title:
--   Pi Lin: exists desc
-- statement:
--   The Pi Lin construction uses the exists desc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/MemIsotypicOfInjective.lean#L70-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/MemIsotypicOfInjective.lean#L70-L85

import Mathlib
import Definitions.hex_a0.hex_19.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_MemIsotypicOfInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.V UpperTheory.V.PiLin

theorem UpperTheory.V.PiLin.exists_desc {M V : Type} [AddCommGroup V] [Module ℂ V] (s s' : M → V)
    (h : ∀ c : M →₀ ℂ, Finsupp.linearCombination ℂ s c = 0 → Finsupp.linearCombination ℂ s' c = 0) :
    ∃ T : V →ₗ[ℂ] V, ∀ m, T (s m) = s' m := by sorry
