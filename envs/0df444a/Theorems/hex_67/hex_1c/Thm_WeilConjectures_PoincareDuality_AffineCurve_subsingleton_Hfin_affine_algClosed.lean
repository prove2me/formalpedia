-- Prove2me | Theorems.hex_67.hex_1c.Thm_WeilConjectures_PoincareDuality_AffineCurve_subsingleton_Hfin_affine_algClosed
-- name    : WeilConjectures.PoincareDuality.AffineCurve.subsingleton_Hfin_affine_algClosed
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T02:12:07.995018+00:00
-- url     : https://prove2.me/theorems/671c7c81-8b57-51ba-9e1e-ab4a399c5986
-- title:
--   Cohomology of a smooth affine curve vanishes in degree at least 2
-- statement:
--   For a smooth affine curve $Y$ over an algebraically closed field $k$, $\ell$ invertible in $k$ and $v\ge2$, $H^v(Y,\mathbb Z/\ell^{\nu+1})=0$.
-- source:
--   SGA 4, tome 3 (re-edition), Exposé IX (M. Artin), Corollaire 5.7, p. 28 (PDF p. 35): the cohomology of a curve over a separably closed field with ℓ-torsion coefficients vanishes in degrees > 2, and in degrees > 1 if the curve is affine. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_de.hex_63.Def_FiniteFields_Etale_FiniteCoefficientTowers
import Definitions.hex_c7.hex_2e.Def_WeilConjectures_Etale_Coefficients
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

open WeilConjectures
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (ℓ : ℕ) [Fact ℓ.Prime] (ν : ℕ)

theorem WeilConjectures.PoincareDuality.AffineCurve.subsingleton_Hfin_affine_algClosed {k : Type} [Field k] [IsAlgClosed k] {Y : Scheme.{0}}
    [IsAffine Y] (c : Y ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c] (hℓ : (ℓ : k) ≠ 0)
    (v : ℕ) (hv : 2 ≤ v) : Subsingleton (Hfin ℓ Y ν v) := by sorry
