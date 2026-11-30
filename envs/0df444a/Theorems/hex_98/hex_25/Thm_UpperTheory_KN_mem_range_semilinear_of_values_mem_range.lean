-- Prove2me | Theorems.hex_98.hex_25.Thm_UpperTheory_KN_mem_range_semilinear_of_values_mem_range
-- name    : UpperTheory.KN.mem_range_semilinear_of_values_mem_range
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:25:03.066975+00:00
-- url     : https://prove2.me/theorems/9825694d-26af-537d-9675-4aaba4059957
-- title:
--   KN: mem range semilinear of values mem range
-- statement:
--   The KN construction uses the mem range semilinear of values mem range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/DeRhamLattices/MemRangeSemilinearOfValuesMemRange.lean#L3-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/DeRhamLattices/MemRangeSemilinearOfValuesMemRange.lean#L3-L68

import Mathlib
import Definitions.hex_a0.hex_27.Def_Development_AutomorphicArithmetic_CyclotomicBounds_DeRhamLattices_MemRangeSemilinearOfValuesMemRange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.KN.mem_range_semilinear_of_values_mem_range :
    ∀ (K M N V U I J : Type) [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module ℂ N] [AddCommGroup V] [Module K V] [AddCommGroup U] [Module ℂ U]
      (σ : K →+* ℂ) (jm : M →ₛₗ[σ] N) (ev : N →ₗ[ℂ] (I → U)) (c0 : V →ₛₗ[σ] U) (b : Module.Basis J K V),
      Submodule.span ℂ (Set.range jm) = ⊤ → Function.Injective ev → LinearIndependent ℂ (fun i => c0 (b i)) →
      (∀ m h, ev (jm m) h ∈ Set.range c0) → ∀ f : N, (∀ h, ev f h ∈ Set.range c0) → f ∈ Set.range jm := by sorry
