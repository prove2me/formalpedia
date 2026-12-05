-- Prove2me | Theorems.hex_a6.hex_28.Thm_WeilConjectures_ProjLine_chartiota_bcMap
-- name    : WeilConjectures.ProjLine.chartiota_bcMap
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T15:14:35.186163+00:00
-- url     : https://prove2.me/theorems/a6282bfc-6e91-56e9-9be6-edd9dc95876c
-- title:
--   The chart inclusions of $\mathbb P^1$ commute with base change
-- statement:
--   For an $R$-algebra map $A\to A'$ and $i\ne j$ in $\{0,1\}$, the chart inclusion $\iota_{ij}$ of $\mathbb P^1_{A'}$ followed by the base change map to $\mathbb P^1_A$ equals $\operatorname{Spec}(A[T]\to A'[T])$ followed by the chart inclusion of $\mathbb P^1_A$.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_7f.hex_82.Def_WeilConjectures_ProjectiveLine

open WeilConjectures
open WeilConjectures.ProjLine
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory Limits MvPolynomial HomogeneousLocalization
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
open CommRingCat (ofHom)
variable (R : Type u) [CommRing R] (A : Type u) [CommRing A] [Algebra R A]
open P1Over
variable (A' : Type u) [CommRing A'] [Algebra R A'] [Algebra A A'] [IsScalarTower R A A']

@[reassoc]

theorem WeilConjectures.ProjLine.chartiota_bcMap (i j : Fin 2) (hij : i ≠ j) :
    chartι R A' i j hij ≫ bcMap R A A' =
      Spec.map (ofHom (Polynomial.mapRingHom (algebraMap A A'))) ≫ chartι R A i j hij := by sorry
