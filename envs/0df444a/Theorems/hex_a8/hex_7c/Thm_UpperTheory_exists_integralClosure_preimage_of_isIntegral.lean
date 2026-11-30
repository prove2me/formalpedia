-- Prove2me | Theorems.hex_a8.hex_7c.Thm_UpperTheory_exists_integralClosure_preimage_of_isIntegral
-- name    : UpperTheory.exists_integralClosure_preimage_of_isIntegral
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:31:34.668738+00:00
-- url     : https://prove2.me/theorems/a87c1e2d-4685-452a-8e95-701874c744df
-- title:
--   Upper Theory: exists integral Closure preimage of is Integral
-- statement:
--   The Upper Theory construction uses the exists integral Closure preimage of is Integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/ExistsIntegralClosurePreimageOfIsIntegral.lean#L4-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/ExistsIntegralClosurePreimageOfIsIntegral.lean#L4-L48

import Mathlib
import Definitions.hex_52.hex_cd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsIntegralClosurePreimageOfIsIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

open Polynomial

theorem UpperTheory.exists_integralClosure_preimage_of_isIntegral :
    ∀ (R E k : Type) [CommRing R] [Field E] [IsAlgClosed E] [Algebra R E] [CommRing k] [IsDomain k] (ψ : integralClosure R E →+* k) (x : k), IsIntegral ℤ x → ∃ y, ψ y = x := by sorry
