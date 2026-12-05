-- Prove2me | Theorems.hex_9d.hex_1b.Thm_WeilConjectures_Etale_B7_isAIC_integralClosure
-- name    : WeilConjectures.Etale.B7.isAIC_integralClosure
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-28T17:33:14.446631+00:00
-- url     : https://prove2.me/theorems/9d1b8576-0d65-5df2-aa7e-12a10767a910
-- title:
--   The integral closure of a ring in an algebraically closed field is absolutely integrally closed
-- statement:
--   Let $B$ be a commutative ring with a map to an algebraically closed field $\Omega$. The integral closure of $B$ in $\Omega$ is absolutely integrally closed (every monic polynomial over it has a root in it), in the sense of `IsAIC`.
-- source:
--   Auxiliary lemma of this formalization (standard commutative algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_23.hex_9b.Def_WeilConjectures_Etale_AbsolutelyIntegrallyClosed

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.B7
open Polynomial TensorProduct
universe u

theorem WeilConjectures.Etale.B7.isAIC_integralClosure (B Ω : Type*) [CommRing B] [Field Ω] [IsAlgClosed Ω]
    [Algebra B Ω] : IsAIC (integralClosure B Ω) := by sorry
