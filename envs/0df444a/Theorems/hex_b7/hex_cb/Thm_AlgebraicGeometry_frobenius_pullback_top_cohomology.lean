-- Prove2me | Theorems.hex_b7.hex_cb.Thm_AlgebraicGeometry_frobenius_pullback_top_cohomology
-- name    : AlgebraicGeometry.frobenius_pullback_top_cohomology
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-05T13:05:55.515435+00:00
-- url     : https://prove2.me/theorems/b7cb1bac-ffce-5b48-bef4-7a626159bfdb
-- title:
--   Frobenius acts by the geometric degree on top cohomology
-- statement:
--   Let $k$ be a finite field of characteristic $p$, $q=|k|$, $\ell\neq p$ a prime, and $f:Y\to\operatorname{Spec}k$ projective, smooth of relative dimension $n$ and geometrically irreducible. Write $Q=\mathbb Q_\ell/\mathbb Z_\ell$, $Y_{\bar k}$ for the base change to an algebraic closure $\bar k$, and $F$ for the base change of the $q$-power Frobenius of $Y$. Then the pullback $F^*$ acts on $H^{2n}(Y_{\bar k},Q)$ as multiplication by $q^n$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 2.9, condition (Var 2), and Exp. XVIII, 1.1.1; P. Deligne, SGA 4½, « Cohomologie étale : les points de départ » (Arcata), VI 3.1. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_be.hex_49.Def_WeilConjectures_Etale_BaseChange
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_d3.hex_1d.Def_WeilConjectures_PoincareDuality_CurveTracePairing

set_option autoImplicit false
open WeilConjectures
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.PoincareDuality

theorem AlgebraicGeometry.frobenius_pullback_top_cohomology (ℓ : ℕ) [Fact ℓ.Prime] {k : Type} [Field k] [Finite k] (p : ℕ) [Fact p.Prime] [CharP k p]
    {Y : Scheme.{0}} (f : Y ⟶ Spec (.of k)) (n : ℕ) [SmoothOfRelativeDimension n f] [GeometricallyIrreducible f]
    (hproj : WeilConjectures.IsProjectiveOver k f) (hℓ : ℓ ≠ p)
    (z : SmallEtaleCohomology (geom f) (qSh ℓ (geom f)) (2 * n)) :
    pullbackH (geomFrob p f) (qAb ℓ) (2 * n) z = (Nat.card k ^ n) • z := by sorry
