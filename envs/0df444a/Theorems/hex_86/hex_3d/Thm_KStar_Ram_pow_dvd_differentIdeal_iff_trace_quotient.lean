-- Prove2me | Theorems.hex_86.hex_3d.Thm_KStar_Ram_pow_dvd_differentIdeal_iff_trace_quotient
-- name    : KStar.Ram.pow_dvd_differentIdeal_iff_trace_quotient
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:11:29.877945+00:00
-- url     : https://prove2.me/theorems/863d9d25-9ca9-4754-ac48-2b90960565e9
-- title:
--   Ram: pow dvd different Ideal iff trace quotient
-- statement:
--   The Ram construction uses the pow dvd different Ideal iff trace quotient property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/InertiaRamification/LocDiffY.lean#L191-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/InertiaRamification/LocDiffY.lean#L191-L218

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

theorem KStar.Ram.pow_dvd_differentIdeal_iff_trace_quotient {p : A} (hp : Prime p) (P : Ideal B) [P.IsPrime]
    [P.LiesOver (Ideal.span {p})] {n k : ℕ} (hk : k ≤ n * P.ramificationIdx A)
    [Algebra (A ⧸ Ideal.span {p ^ n}) (B ⧸ P ^ (n * P.ramificationIdx A))]
    [IsScalarTower A (A ⧸ Ideal.span {p ^ n}) (B ⧸ P ^ (n * P.ramificationIdx A))] :
    P ^ k ∣ differentIdeal A B ↔ ∀ x ∈ P ^ (n * P.ramificationIdx A - k),
      Algebra.trace (A ⧸ Ideal.span {p ^ n}) (B ⧸ P ^ (n * P.ramificationIdx A))
        (Ideal.Quotient.mk _ x) = 0 := by sorry
