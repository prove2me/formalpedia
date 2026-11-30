-- Prove2me | Theorems.hex_87.hex_e6.Thm_KStar_Ram_mk_trace_eq_trace_quotient
-- name    : KStar.Ram.mk_trace_eq_trace_quotient
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:11:11.154994+00:00
-- url     : https://prove2.me/theorems/87e664a0-c047-4410-b82d-196f20205415
-- title:
--   Ram: mk trace eq trace quotient
-- statement:
--   The Ram construction uses the mk trace eq trace quotient property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/InertiaRamification/LocDiffY.lean#L154-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/InertiaRamification/LocDiffY.lean#L154-L164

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
omit [CharZero A]

theorem KStar.Ram.mk_trace_eq_trace_quotient {p : A} (hp : Prime p) (n : ℕ) {Q₁ Q₂ : Ideal B}
    (hc : IsCoprime Q₁ Q₂) (h : Q₁ * Q₂ = Ideal.span {algebraMap A B (p ^ n)})
    [Algebra (A ⧸ Ideal.span {p ^ n}) (B ⧸ Q₁)]
    [IsScalarTower A (A ⧸ Ideal.span {p ^ n}) (B ⧸ Q₁)] {x : B} (hx : x ∈ Q₂) :
    Ideal.Quotient.mk (Ideal.span {p ^ n}) (Algebra.trace A B x) =
      Algebra.trace (A ⧸ Ideal.span {p ^ n}) (B ⧸ Q₁) (Ideal.Quotient.mk Q₁ x) := by sorry
