-- Prove2me | Theorems.hex_d4.hex_b6.Thm_Nikodym_MultiQuad_exists_isSquare_of_primes
-- name    : Nikodym.MultiQuad.exists_isSquare_of_primes
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:36:32.671258+00:00
-- url     : https://prove2.me/theorems/d4b6712e-f3ea-4c01-9424-2ea8a6ad2504
-- title:
--   Multi Quad: exists is Square of primes
-- statement:
--   Blueprint L01: in a finite field of odd prime cardinality, at least one of `ℓ`, `ℓ'`,
--   `ℓℓ'` is a square.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Legendre.lean#L47-L70
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Legendre.lean#L47-L70

import Definitions.hex_59.hex_f7.Def_Nikodym_MultiQuadratic_Order
import Definitions.hex_29.hex_6e.Def_Nikodym_MultiQuadratic_Legendre
set_option autoImplicit true
open MvPolynomial
open Nikodym Nikodym.MultiQuad
noncomputable section
variable {m : ℕ}

theorem Nikodym.MultiQuad.exists_isSquare_of_primes {F : Type*} [Field F] [Fintype F]
    (hp : (Fintype.card F).Prime) (hodd : Odd (Fintype.card F)) {ℓ ℓ' : ℕ}
    (hℓ : ℓ.Prime) (hℓ' : ℓ'.Prime) (h1 : ℓ < Fintype.card F)
    (h2 : ℓ' < Fintype.card F) :
    IsSquare (ℓ : F) ∨ IsSquare (ℓ' : F) ∨ IsSquare ((ℓ * ℓ' : ℕ) : F) := by sorry
