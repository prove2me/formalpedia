-- Prove2me | Theorems.hex_aa.hex_5b.Thm_WeilConjectures_Etale_trace_torsMap_pow
-- name    : WeilConjectures.Etale.trace_torsMap_pow
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-07T14:00:27.720543+00:00
-- url     : https://prove2.me/theorems/aa5bcc5a-44a4-5bf5-94d9-d23c40a7e9d0
-- title:
--   The trace of a power of an endomorphism of an $\ell$-divisible group on its $\ell^{\nu+1}$-torsion is the reduction modulo $\ell^{\nu+1}$ of the trace of the power of its $\ell$-adic matrix
-- statement:
--   Let $\ell$ be a prime number, $r$ a natural number, and $A$ an abelian group such that every element of $A$ is divisible by $\ell$ and, for every $\nu$, the $\ell^{\nu+1}$-torsion $A[\ell^{\nu+1}]$ (`Etale.tors`) has $\ell^{r(\nu+1)}$ elements. Let $\varphi$ be an additive endomorphism of $A$ and $\nu$, $m$ natural numbers.
--
--   Then the trace over $\mathbb Z/\ell^{\nu+1}$ of the $m$-th power of the endomorphism of $A[\ell^{\nu+1}]$ induced by $\varphi$ equals the image in $\mathbb Z/\ell^{\nu+1}$ of the trace of the $m$-th power of the matrix `tateMatrix hdiv hcard φ` with entries in $\mathbb Z_\ell$.
-- source:
--   Auxiliary statement of this formalization (standard algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Free
import Definitions.hex_61.hex_f3.Def_WeilConjectures_Etale_PadicSystems
import Definitions.hex_b5.hex_dd.Def_WeilConjectures_Etale_TateBases
import Definitions.hex_94.hex_42.Def_WeilConjectures_Etale_TateMatrix
set_option autoImplicit false

open scoped BigOperators
open WeilConjectures.Etale
variable {ℓ : ℕ} [Fact ℓ.Prime] {r : ℕ} {A : Type*} [AddCommGroup A]
  (hdiv : ∀ y : A, ∃ x, ℓ • x = y)
  (hcard : ∀ ν, Nat.card (WeilConjectures.Etale.tors A (ℓ ^ (ν + 1))) = ℓ ^ (r * (ν + 1)))
variable (β : ∀ ν : ℕ, WeilConjectures.Etale.tors A (ℓ ^ (ν + 1)) →+ WeilConjectures.Etale.tors A (ℓ ^ (ν + 1)) →+ ZMod (ℓ ^ (ν + 1)))
  (hβ : ∀ ν x y, β ν (WeilConjectures.Etale.mulL ℓ ν x) (WeilConjectures.Etale.mulL ℓ ν y) = WeilConjectures.Etale.redZ ν (β (ν + 1) x y))

theorem WeilConjectures.Etale.trace_torsMap_pow (φ : A →+ A) (ν m : ℕ) :
    LinearMap.trace (ZMod (ℓ ^ (ν + 1))) (WeilConjectures.Etale.tors A (ℓ ^ (ν + 1)))
        ((WeilConjectures.Etale.torsMap φ _).toZModLinearMap (ℓ ^ (ν + 1)) ^ m) =
      PadicInt.toZModPow (ν + 1) ((WeilConjectures.Etale.tateMatrix hdiv hcard φ) ^ m).trace := by sorry
