-- Prove2me | Theorems.hex_58.hex_7d.Thm_WeilConjectures_PoincareDuality_CurveDu_H_map_shriek_iotaQ_injective
-- name    : WeilConjectures.PoincareDuality.CurveDu.H_map_shriek_iotaQ_injective
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T17:26:20.483725+00:00
-- url     : https://prove2.me/theorems/587de74d-a0e0-531d-9140-5bf7d181b792
-- title:
--   Degree-two compactly supported cohomology, finite and divisible
-- statement:
--   Here $X$ is a smooth proper integral curve over an algebraically closed field $K$, $i:Z\to X$ a closed subscheme with open complement $U$ and $j:U\to X$, $\ell$ a prime invertible in $K$, $\Lambda_\nu=\mathbb Z/\ell^{\nu+1}$ and $\mathbb Q_\ell/\mathbb Z_\ell$ the coefficient group of the trace. The map $H^2(X,j_!\Lambda_\nu)\to H^2(X,j_!\mathbb Q_\ell/\mathbb Z_\ell)$ is injective.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_51.hex_a3.Def_WeilConjectures_PoincareDuality_CurveDualityAux

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.CurveDu
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.PoincareDuality.ExtQ WeilConjectures.PoincareDuality.CurveTr
set_option backward.isDefEq.respectTransparency.types false
variable (ℓ : ℕ) [Fact ℓ.Prime]
variable {K : Type} [Field K] [IsAlgClosed K]
  {Cb : Scheme.{0}} [IsIntegral Cb] (c : Cb ⟶ Spec (.of K)) [IsProper c]
  [SmoothOfRelativeDimension 1 c] {D : Scheme.{0}} (i : D ⟶ Cb) [IsClosedImmersion i]
  [IsFinite (i ≫ c)]
include c

theorem WeilConjectures.PoincareDuality.CurveDu.H_map_shriek_iotaQ_injective (hℓ : (ℓ : K) ≠ 0) (ν : ℕ) :
    Function.Injective
      (Sheaf.H.map ((shriek (jCompl i)).map (ιX ℓ (openCompl i).toScheme ν)) 2) := by sorry
