-- Prove2me | Theorems.hex_8f.hex_53.Thm_WeilConjectures_PoincareDuality_TraceFK_chartNorm_fibrePoints
-- name    : WeilConjectures.PoincareDuality.TraceFK.chartNorm_fibrePoints
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T09:00:22.521634+00:00
-- url     : https://prove2.me/theorems/8f53a9ec-7eae-5469-bc57-e5a6f40fdee7
-- title:
--   The norm of a finite algebra over an algebraically closed field
-- statement:
--   For a geometric point $s$ of $Y$ with values in an algebraically closed field, `fibreWeight f s t` is the length of the local ring of the fibre at the point $t$ above $s$. If the fibre of $f$ over $s$ is $\operatorname{Spec}B$ with $B$ finite over $K$, then for $x\in B$, $N_{B/K}(x)=\prod_t x(t)^{\text{fibreWeight}(t)}$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_3e.hex_d9.Def_WeilConjectures_Etale_FinPointRadHeavy
import Definitions.hex_39.hex_63.Def_WeilConjectures_Etale_FinitePushforwardStalkHeavy1
import Definitions.hex_7a.hex_5b.Def_WeilConjectures_Etale_FiniteSplitResidueFieldsPolynomial
import Mathlib
import Definitions.hex_6b.hex_ef.Def_WeilConjectures_Etale_TraceFlatFibreRank
import Definitions.hex_22.hex_f2.Def_WeilConjectures_Etale_TraceFlatNormalization

open WeilConjectures
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.PoincareDuality.TraceFK.chartNorm_fibrePoints {X Y : Scheme.{0}} (f : X ⟶ Y) [IsFinite f]
    {K : Type} [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Y)
    {B : CommRingCat.{0}} (ψ : CommRingCat.of K ⟶ B) (hfin : ψ.hom.Finite)
    (e : pullback s f ≅ Spec B) (he : e.hom ≫ Spec.map ψ = pullback.fst s f)
    (x : B) :
    let : Algebra K B := ψ.hom.toAlgebra
    let : Module.Finite K B := hfin
    let : Finite (FibPt f s) := fibPt_finite
    let : Fintype (FibPt f s) := Fintype.ofFinite _
    Algebra.norm K x =
      ∏ t : FibPt f s, geometricFibrePoints f s ψ e he t x ^ fibreWeight f s t := by sorry
