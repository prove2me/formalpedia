-- Prove2me | Theorems.hex_7d.hex_b9.Thm_WeilConjectures_Etale_pairMatrix_adj
-- name    : WeilConjectures.Etale.pairMatrix_adj
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-07T14:00:29.830776+00:00
-- url     : https://prove2.me/theorems/7db9b63e-cbd3-5c14-abae-eb3280a25c73
-- title:
--   If two endomorphisms of an $\ell$-divisible group are adjoint on torsion for a compatible system of pairings, their $\ell$-adic matrices are related by the matrix of the pairing
-- statement:
--   Let $\ell$ be a prime number, $r$ a natural number, and $A$ an abelian group such that every element of $A$ is divisible by $\ell$ and, for every $\nu$, the $\ell^{\nu+1}$-torsion $A[\ell^{\nu+1}]$ (`Etale.tors`) has $\ell^{r(\nu+1)}$ elements. Let $\beta_\nu\colon A[\ell^{\nu+1}]\times A[\ell^{\nu+1}]\to\mathbb Z/\ell^{\nu+1}$ be a family of biadditive pairings that is compatible with the levels: $\beta_\nu(\ell x,\ell y)$ is the reduction of $\beta_{\nu+1}(x,y)$ for $x,y\in A[\ell^{\nu+2}]$. Let $\psi$ and $\varphi$ be additive endomorphisms of $A$ such that, at every level, $\beta_\nu(\psi(x),y)=\beta_\nu(x,\varphi(y))$ for all $x,y\in A[\ell^{\nu+1}]$.
--
--   Then ${}^tT_\psi\cdot B=B\cdot T_\varphi$, where $T_\psi$, $T_\varphi$ are the matrices `tateMatrix hdiv hcard` of $\psi$ and $\varphi$ and $B$ is `pairMatrix hdiv hcard β hβ`.
-- source:
--   Auxiliary statement of this formalization (standard algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Free
import Definitions.hex_61.hex_f3.Def_WeilConjectures_Etale_PadicSystems
import Definitions.hex_3c.hex_ca.Def_WeilConjectures_Etale_PairingMatrix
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

theorem WeilConjectures.Etale.pairMatrix_adj (ψ φ : A →+ A)
    (hadj : ∀ ν x y, β ν (WeilConjectures.Etale.torsMap ψ _ x) y = β ν x (WeilConjectures.Etale.torsMap φ _ y)) :
    (WeilConjectures.Etale.tateMatrix hdiv hcard ψ).transpose * WeilConjectures.Etale.pairMatrix hdiv hcard β hβ =
      WeilConjectures.Etale.pairMatrix hdiv hcard β hβ * WeilConjectures.Etale.tateMatrix hdiv hcard φ := by sorry
