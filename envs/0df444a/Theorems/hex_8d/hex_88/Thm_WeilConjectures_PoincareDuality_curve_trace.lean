-- Prove2me | Theorems.hex_8d.hex_88.Thm_WeilConjectures_PoincareDuality_curve_trace
-- name    : WeilConjectures.PoincareDuality.curve_trace
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T18:00:28.466826+00:00
-- url     : https://prove2.me/theorems/8d88d76c-f64c-5b19-8934-99aa1e53c33f
-- title:
--   The trace for curves
-- statement:
--   Here $X$ is a smooth proper integral curve over an algebraically closed field $K$, $i:Z\to X$ a closed subscheme with open complement $U$ and $j:U\to X$, $\ell$ a prime invertible in $K$, $\Lambda_\nu=\mathbb Z/\ell^{\nu+1}$ and $\mathbb Q_\ell/\mathbb Z_\ell$ the coefficient group of the trace. $H^2(X,j_!\mathbb Q_\ell/\mathbb Z_\ell)\cong\mathbb Q_\ell/\mathbb Z_\ell$, and $H^r(X,j_!\mathbb Q_\ell/\mathbb Z_\ell)=0$ for $r>2$.
-- source:
--   Freitag–Kiehl, Etale Cohomology and the Weil Conjecture (1988), Ch. II, construction of the trace for curves, pp. 136–137 (PDF pp. 152–153): H²(X, μ_n) ≅ ℤ/n through the Kummer sequence, and for a non-complete curve through its smooth compactification. SGA 4, tome 3 (re-edition), Exposé IX (M. Artin), Corollaire 5.7, p. 28 (PDF p. 35): the cohomology of a curve over a separably closed field with ℓ-torsion coefficients vanishes in degrees > 2, and in degrees > 1 if the curve is affine. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_b6.hex_63.Def_WeilConjectures_PoincareDuality_CurveTracePairingComplement

open WeilConjectures
open WeilConjectures.PoincareDuality
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency.types false
variable (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
  {Cb : Scheme.{0}} [IsIntegral Cb] (c : Cb ⟶ Spec (.of K)) [IsProper c]
  [SmoothOfRelativeDimension 1 c] {D : Scheme.{0}} (i : D ⟶ Cb) [IsClosedImmersion i]
  [IsFinite (i ≫ c)]
include c

theorem WeilConjectures.PoincareDuality.curve_trace (hℓ : (ℓ : K) ≠ 0) :
    Nonempty (SmallEtaleCohomology Cb ((shriek (jCompl i)).obj (qSh ℓ (openCompl i).toScheme)) 2
      ≃+ QlZl ℓ) ∧
    ∀ r, 2 < r →
      Subsingleton (SmallEtaleCohomology Cb ((shriek (jCompl i)).obj (qSh ℓ (openCompl i).toScheme))
        r) := by sorry
