-- Prove2me | Theorems.hex_77.hex_f4.Thm_WeilConjectures_Etale_TraceFlat_fibreWeight_eq_finrank_of_spec
-- name    : WeilConjectures.Etale.TraceFlat.fibreWeight_eq_finrank_of_spec
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T08:59:41.052697+00:00
-- url     : https://prove2.me/theorems/77f44b36-c265-5b59-98a5-5d33e974b836
-- title:
--   The fibre weight is the length of the fibre local ring in any affine model
-- statement:
--   Let $f:X\to Y$ be finite, $K$ algebraically closed, $s:\operatorname{Spec}K\to Y$, $t$ a fibre point over $s$ and $X\times_Y\operatorname{Spec}K\cong\operatorname{Spec}B$ over $K$ with $B$ finite (universe $0$). The $K$-dimension of the localization of $B$ at the image of $t$ equals the fibre weight of $t$.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_6b.hex_ef.Def_WeilConjectures_Etale_TraceFlatFibreRank
import Definitions.hex_0d.hex_17.Def_WeilConjectures_Etale_TraceFlatIntrinsic
import Definitions.hex_22.hex_f2.Def_WeilConjectures_Etale_TraceFlatNormalization

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.TraceFlat
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.TraceFlat.fibreWeight_eq_finrank_of_spec {X Y : Scheme.{0}} (f : X ⟶ Y) [IsFinite f]
    {K : Type} [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Y) (t : FibPt f s)
    {B : CommRingCat.{0}} (ψ : CommRingCat.of K ⟶ B) (hfin : ψ.hom.Finite)
    (e : pullback s f ≅ Spec B) (he : e.hom ≫ Spec.map ψ = pullback.fst s f) :
    letI : Algebra K B := ψ.hom.toAlgebra
    Module.finrank K (Localization.AtPrime ((geometricLift f s t ≫ e.hom) default).asIdeal) =
      fibreWeight f s t := by sorry
