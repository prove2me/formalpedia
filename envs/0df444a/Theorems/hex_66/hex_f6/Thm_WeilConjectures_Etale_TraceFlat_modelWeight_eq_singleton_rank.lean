-- Prove2me | Theorems.hex_66.hex_f6.Thm_WeilConjectures_Etale_TraceFlat_modelWeight_eq_singleton_rank
-- name    : WeilConjectures.Etale.TraceFlat.modelWeight_eq_singleton_rank
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T07:29:07.750523+00:00
-- url     : https://prove2.me/theorems/66f6d994-ea6d-5970-828b-7698e3044b40
-- title:
--   The point weight in an affine model is the rank of an open singleton
-- statement:
--   For $f:X\to Y$ finite, $K$ algebraically closed, a geometric fibre identified with $\operatorname{Spec}B$, and an open immersion $P\to X\times_Y\operatorname{Spec}K$ onto the single point of a fibre point $t$ (universe $0$), the weight of the $K$-point of $B$ corresponding to $t$ equals the rank of $P\to\operatorname{Spec}K$.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_0d.hex_17.Def_WeilConjectures_Etale_TraceFlatIntrinsic

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.TraceFlat
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
variable {X Y : Scheme.{0}} (f : X ⟶ Y)
  {K : Type} [Field K] (s : Spec (.of K) ⟶ Y)
variable [IsFinite f] [IsAlgClosed K]

theorem WeilConjectures.Etale.TraceFlat.modelWeight_eq_singleton_rank {B : CommRingCat.{0}}
    (ψ : CommRingCat.of K ⟶ B) (hfin : ψ.hom.Finite) (e : pullback s f ≅ Spec B)
    (he : e.hom ≫ Spec.map ψ = pullback.fst s f)
    {P : Scheme.{0}} (i : P ⟶ pullback s f) [IsOpenImmersion i] (t : FibPt f s)
    (hi : Set.range i = {geometricLift f s t default}) :
    letI : Algebra K B := ψ.hom.toAlgebra
    letI : Module.Finite K B := hfin
    pointWeight (geometricFibrePoints f s ψ e he t) =
      (i ≫ pullback.fst s f).finrank default := by sorry
