-- Prove2me | Theorems.hex_cc.hex_a4.Thm_UpperTheory_Reformulated_B_NormLtOne_norm_lt_one
-- name    : UpperTheory.Reformulated.B.NormLtOne.norm_lt_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:49:24.353828+00:00
-- url     : https://prove2.me/theorems/cca44d4c-fbdd-53f2-927c-b6a652176c70
-- title:
--   Norm Lt One: norm lt one
-- statement:
--   The Norm Lt One construction uses the norm lt one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/NormLtOne.lean#L5-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/NormLtOne.lean#L5-L43

import Mathlib
import Definitions.hex_79.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_NormLtOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.Reformulated UpperTheory.Reformulated.B UpperTheory.Reformulated.B.NormLtOne

theorem UpperTheory.Reformulated.B.NormLtOne.norm_lt_one {l : ℕ} [Fact l.Prime] {O R : Type} [CommRing O] [Algebra ℤ_[l] O]
    [Algebra O (PadicAlgCl l)] [IsScalarTower ℤ_[l] O (PadicAlgCl l)] [CommRing R] [IsLocalRing R] [Algebra O R]
    (y : R →ₐ[O] PadicAlgCl l) (a : R) (ha : a ∈ IsLocalRing.maximalIdeal R) : ‖y a‖ < 1 := by sorry
