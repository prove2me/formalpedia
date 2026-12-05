-- Prove2me | Theorems.hex_78.hex_c8.Thm_WeilConjectures_PoincareDuality_TrC2_mem_range_of_tors
-- name    : WeilConjectures.PoincareDuality.TrC2.mem_range_of_tors
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T20:08:54.648755+00:00
-- url     : https://prove2.me/theorems/78c8eb5d-0f77-556e-bf36-531ca8773f5e
-- title:
--   A torsion element of $\mathbb Q_\ell/\mathbb Z_\ell$ lies in the image of a level of the right size
-- statement:
--   Let $A\cong\mathbb Q_\ell/\mathbb Z_\ell$, $B$ an abelian group of order $\ell^{\nu+1}$ killed by $\ell^{\nu+1}$, and $\iota:B\to A$ injective. Every $a\in A$ with $\ell^{\nu+1}a=0$ is of the form $\iota(b)$.
-- source:
--   Auxiliary step, of this formalization, in the proof of “Duality inputs transported along a finite étale cover”; no specific literature source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_b6.hex_63.Def_WeilConjectures_PoincareDuality_CurveTracePairingComplement

open WeilConjectures WeilConjectures.PoincareDuality
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.PoincareDuality
set_option backward.isDefEq.respectTransparency.types false
variable (ℓ : ℕ) [Fact ℓ.Prime]

theorem WeilConjectures.PoincareDuality.TrC2.mem_range_of_tors {A B : Type*} [AddCommGroup A] [AddCommGroup B] (eA : A ≃+ QlZl ℓ)
    (ν : ℕ) (ι : B →+ A) (hι : Function.Injective ι) (hc : Nat.card B = ℓ ^ (ν + 1))
    (hk : ∀ b : B, ℓ ^ (ν + 1) • b = 0) (a : A) (ha : ℓ ^ (ν + 1) • a = 0) : ∃ b, ι b = a := by sorry
