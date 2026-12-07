-- Prove2me | Theorems.hex_57.hex_00.Thm_WeilConjectures_Etale_trace_pow_eq_of_adj
-- name    : WeilConjectures.Etale.trace_pow_eq_of_adj
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-07T14:00:16.409217+00:00
-- url     : https://prove2.me/theorems/570096b6-2165-5d07-a3d4-c9f474a97e73
-- title:
--   Square matrices $A$, $M$ over a commutative ring with ${}^tA\,B=B\,M$ for a matrix $B$ of unit determinant have powers with equal traces
-- statement:
--   Let $r$ be a natural number, $R$ a commutative ring, and $A_m$, $B_m$, $M_m$ square matrices of size $r$ over $R$ such that ${}^tA_m\,B_m=B_m\,M_m$ and $\det B_m$ is a unit. Let $m$ be a natural number.
--
--   Then the traces of $A_m^{\,m}$ and of $M_m^{\,m}$ are equal.
-- source:
--   Auxiliary statement of this formalization (standard algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Free
import Definitions.hex_61.hex_f3.Def_WeilConjectures_Etale_PadicSystems
import Definitions.hex_b5.hex_dd.Def_WeilConjectures_Etale_TateBases
set_option autoImplicit false

open scoped BigOperators
open WeilConjectures.Etale
variable {ℓ : ℕ} [Fact ℓ.Prime] {r : ℕ} {A : Type*} [AddCommGroup A]
  (hdiv : ∀ y : A, ∃ x, ℓ • x = y)
  (hcard : ∀ ν, Nat.card (WeilConjectures.Etale.tors A (ℓ ^ (ν + 1))) = ℓ ^ (r * (ν + 1)))
variable (β : ∀ ν : ℕ, WeilConjectures.Etale.tors A (ℓ ^ (ν + 1)) →+ WeilConjectures.Etale.tors A (ℓ ^ (ν + 1)) →+ ZMod (ℓ ^ (ν + 1)))
  (hβ : ∀ ν x y, β ν (WeilConjectures.Etale.mulL ℓ ν x) (WeilConjectures.Etale.mulL ℓ ν y) = WeilConjectures.Etale.redZ ν (β (ν + 1) x y))

theorem WeilConjectures.Etale.trace_pow_eq_of_adj {R : Type*} [CommRing R] {Aₘ Bₘ Mₘ : Matrix (Fin r) (Fin r) R}
    (hadj : Aₘ.transpose * Bₘ = Bₘ * Mₘ) (hB : IsUnit Bₘ.det) (m : ℕ) :
    (Aₘ ^ m).trace = (Mₘ ^ m).trace := by sorry
