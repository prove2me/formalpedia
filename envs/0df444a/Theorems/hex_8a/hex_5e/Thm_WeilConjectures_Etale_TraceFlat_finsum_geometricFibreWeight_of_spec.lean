-- Prove2me | Theorems.hex_8a.hex_5e.Thm_WeilConjectures_Etale_TraceFlat_finsum_geometricFibreWeight_of_spec
-- name    : WeilConjectures.Etale.TraceFlat.finsum_geometricFibreWeight_of_spec
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:09:34.889797+00:00
-- url     : https://prove2.me/theorems/8a5e7cb8-a3b3-59fc-941b-401022851003
-- title:
--   Point weights of a geometric fibre sum to the rank
-- statement:
--   Let $f:X\to Y$ be finite flat, $K$ algebraically closed, $s:\operatorname{Spec}K\to Y$ and $X\times_Y\operatorname{Spec}K\cong\operatorname{Spec}B$ over $K$ with $B$ finite (universe $0$). The sum over fibre points $t$ of $f$ over $s$ of the weights of the corresponding $K$-points of $B$ equals the rank of $f$ at the image of $s$.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_6b.hex_ef.Def_WeilConjectures_Etale_TraceFlatFibreRank

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.TraceFlat
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
variable {X Y : Scheme.{0}} (f : X ⟶ Y) {K : Type} [Field K]
  (s : Spec (.of K) ⟶ Y)
variable [IsFinite f] [Flat f] [IsAlgClosed K]

theorem WeilConjectures.Etale.TraceFlat.finsum_geometricFibreWeight_of_spec {B : CommRingCat.{0}}
    (ψ : CommRingCat.of K ⟶ B) (hfin : ψ.hom.Finite)
    (e : pullback s f ≅ Spec B)
    (he : e.hom ≫ Spec.map ψ = pullback.fst s f) :
    letI : Algebra K B := ψ.hom.toAlgebra
    letI : Module.Finite K B := hfin
    (∑ᶠ t : FibPt f s, pointWeight (geometricFibrePoints f s ψ e he t)) = f.finrank (s default) := by sorry
