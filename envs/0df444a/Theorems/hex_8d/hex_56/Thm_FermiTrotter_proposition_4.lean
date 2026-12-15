-- Prove2me | Theorems.hex_8d.hex_56.Thm_FermiTrotter_proposition_4
-- name    : FermiTrotter.proposition_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:38:20.263799+00:00
-- url     : https://prove2.me/theorems/8d56bf4d-cfe0-5322-9324-b823c4121326
-- title:
--   Proposition 4 — properties of the fermionic seminorm
-- statement:
--   Let $0\le\eta\le n$. (1) $\|\lambda X\|_\eta=|\lambda|\,\|X\|_\eta$ for number-preserving $X$ and $\lambda\in\mathbb C$; (2) $\|X+Y\|_\eta\le\|X\|_\eta+\|Y\|_\eta$ and (3) $\|XY\|_\eta\le\|X\|_\eta\|Y\|_\eta$ for number-preserving $X,Y$; (4) $\|I\|_\eta=1$; (5) $\|UXW\|_\eta=\|X\|_\eta$ for number-preserving $U,X,W$ with $U,W$ unitary; (6) $\|X^\dagger\|_\eta=\|X\|_\eta$ for number-preserving $X$.
--
--   Differences from the source:
--   - encoding: max over the η-electron manifold (Eq. (33)) → real supremum ⨆ over the unit vectors of the η-electron subspace; reason: bounded and attained on the compact unit sphere when 0 ≤ η ≤ n, so it is the same maximum
-- source:
--   Su, Huang, Campbell, Nearly tight Trotterization of interacting electrons, arXiv:2012.09194v2, Proposition 4 (p. 13)

import Mathlib
import Definitions.hex_13.hex_b8.Def_RealTsirelson_Fermion
import Definitions.hex_91.hex_87.Def_FermiTrotter_Basic

open scoped Matrix ComplexOrder InnerProductSpace

namespace FermiTrotter

/-- **Proposition 4** (seminorm properties, p. 13). For `0 ≤ η ≤ n`:
1. `‖λX‖_η = |λ| ‖X‖_η` for number-preserving `X`;
2. `‖X + Y‖_η ≤ ‖X‖_η + ‖Y‖_η` for number-preserving `X, Y`;
3. `‖XY‖_η ≤ ‖X‖_η ‖Y‖_η` for number-preserving `X, Y`;
4. `‖I‖_η = 1`;
5. `‖UXW‖_η = ‖X‖_η` for number-preserving `U, X, W` with `U, W` unitary;
6. `‖X†‖_η = ‖X‖_η` for number-preserving `X`. -/
theorem proposition_4 (n η : ℕ) (hη : η ≤ n) :
    (∀ (X : Op n) (lam : ℂ), IsNumberPreserving X → seminorm η (lam • X) = ‖lam‖ * seminorm η X) ∧
    (∀ X Y : Op n, IsNumberPreserving X → IsNumberPreserving Y →
      seminorm η (X + Y) ≤ seminorm η X + seminorm η Y) ∧
    (∀ X Y : Op n, IsNumberPreserving X → IsNumberPreserving Y →
      seminorm η (X * Y) ≤ seminorm η X * seminorm η Y) ∧
    seminorm η (1 : Op n) = 1 ∧
    (∀ U X W : Op n, IsNumberPreserving U → IsNumberPreserving X → IsNumberPreserving W →
      U ∈ Matrix.unitaryGroup (RealTsirelson.Fock n) ℂ →
      W ∈ Matrix.unitaryGroup (RealTsirelson.Fock n) ℂ →
      seminorm η (U * X * W) = seminorm η X) ∧
    (∀ X : Op n, IsNumberPreserving X → seminorm η Xᴴ = seminorm η X) := by sorry

end FermiTrotter
