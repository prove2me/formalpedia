-- Prove2me | Theorems.hex_cc.hex_4b.Thm_KStar_Ram_dvd_differentIdeal_iff_trace
-- name    : KStar.Ram.dvd_differentIdeal_iff_trace
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:10:44.875639+00:00
-- url     : https://prove2.me/theorems/cc4b7d3c-021f-4687-9363-a0ad43cfb160
-- title:
--   Ram: dvd different Ideal iff trace
-- statement:
--   The Ram construction uses the dvd different Ideal iff trace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/InertiaRamification/LocDiffY.lean#L144-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/InertiaRamification/LocDiffY.lean#L144-L150

import Mathlib
import Definitions.hex_c1.hex_91.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_LocDiffY
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KStar KStar.Ram
variable {A B : Type*} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [CommRing B]
  [IsDedekindDomain B] [Algebra A B] [Module.IsTorsionFree A B] [Module.Finite A B] [CharZero A]

theorem KStar.Ram.dvd_differentIdeal_iff_trace {a : A} (ha : a ≠ 0) {I J : Ideal B}
    (h : I * J = Ideal.span {algebraMap A B a}) :
    I ∣ differentIdeal A B ↔ ∀ x ∈ J, a ∣ Algebra.trace A B x := by sorry
