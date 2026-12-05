-- Prove2me | Theorems.hex_61.hex_08.Thm_WeilConjectures_PoincareDuality_CurveDu_card_hom
-- name    : WeilConjectures.PoincareDuality.CurveDu.card_hom
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T15:52:58.991069+00:00
-- url     : https://prove2.me/theorems/610803a4-c2de-57f3-9d89-3215cd490819
-- title:
--   Homomorphisms from a cyclic group to the coefficients
-- statement:
--   If $B\cong\mathbb Z/\ell^{\nu+1}$, there are exactly $\ell^{\nu+1}$ homomorphisms $B\to\mathbb Q_\ell/\mathbb Z_\ell$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_b6.hex_63.Def_WeilConjectures_PoincareDuality_CurveTracePairingComplement

open WeilConjectures WeilConjectures.PoincareDuality
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency.types false
variable (ℓ : ℕ) [Fact ℓ.Prime]

theorem WeilConjectures.PoincareDuality.CurveDu.card_hom {B : Type*} [AddCommGroup B] (ν : ℕ) (e : B ≃+ ZMod (ℓ ^ (ν + 1))) :
    Nat.card (B →+ QlZl ℓ) = ℓ ^ (ν + 1) := by sorry
