-- Prove2me | Theorems.hex_74.hex_28.Thm_WeilConjectures_Etale_TraceFlat_geometricFibrePoints_apply_default
-- name    : WeilConjectures.Etale.TraceFlat.geometricFibrePoints_apply_default
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T07:29:06.902915+00:00
-- url     : https://prove2.me/theorems/74280ac1-45f1-5ee8-a554-6b3764747136
-- title:
--   Fibre points correspond to primes of the fibre algebra
-- statement:
--   For $f:X\to Y$, $K$ algebraically closed, $s:\operatorname{Spec}K\to Y$ and an identification of the geometric fibre with $\operatorname{Spec}B$, $B$ finite over $K$ (universe $0$): the prime of $B$ attached to the $K$-point corresponding to a fibre point $t$ is the image of $t$ in $\operatorname{Spec}B$.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_0d.hex_17.Def_WeilConjectures_Etale_TraceFlatIntrinsic

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.TraceFlat
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
variable {X Y : Scheme.{0}} (f : X ⟶ Y)
  {K : Type} [Field K] (s : Spec (.of K) ⟶ Y)

theorem WeilConjectures.Etale.TraceFlat.geometricFibrePoints_apply_default [IsAlgClosed K] {B : CommRingCat.{0}}
    (ψ : CommRingCat.of K ⟶ B) (hfin : ψ.hom.Finite) (e : pullback s f ≅ Spec B)
    (he : e.hom ≫ Spec.map ψ = pullback.fst s f) (t : FibPt f s) :
    letI : Algebra K B := ψ.hom.toAlgebra
    letI : Module.Finite K B := hfin
    pointPrimeEquiv K B (geometricFibrePoints f s ψ e he t) =
      (geometricLift f s t ≫ e.hom) default := by sorry
