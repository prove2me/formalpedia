-- Prove2me | Theorems.hex_ca.hex_f4.Thm_Sublemma_MO_mo_513707
-- name    : Sublemma.MO.mo_513707
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T19:44:09.537489+00:00
-- url     : https://prove2.me/theorems/caf4187e-86df-502b-8f3b-27b74101ba52
-- title:
--   Four relations that force an abelian group tuple to vanish
-- statement:
--   Suppose $a,b,c,d$ in an additive abelian group satisfy $-a+b=0$, $-3b+c+d=0$, $2a-3b+2c=0$ and $a-2b+c=0$. Prove that all four elements vanish.
-- source:
--   https://mathoverflow.net/questions/513707

import Mathlib.Tactic.Abel

set_option autoImplicit false

namespace Sublemma.MO
theorem mo_513707 : ∀ {G : Type*} [AddCommGroup G] (a b c d : G)
    (_h₁ : -a+b = 0)
    (_h₂ : -(3:ℤ) • b+c+d = 0)
    (_h₆ : (2:ℤ) • a-(3:ℤ) • b+(2:ℤ) • c = 0)
    (_h₇ : a-(2:ℤ) • b+c = 0),
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by sorry
end Sublemma.MO
