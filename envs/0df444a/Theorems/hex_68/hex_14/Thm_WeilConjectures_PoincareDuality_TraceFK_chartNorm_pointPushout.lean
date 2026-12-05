-- Prove2me | Theorems.hex_68.hex_14.Thm_WeilConjectures_PoincareDuality_TraceFK_chartNorm_pointPushout
-- name    : WeilConjectures.PoincareDuality.TraceFK.chartNorm_pointPushout
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:43:54.173176+00:00
-- url     : https://prove2.me/theorems/6814cae3-97cb-5686-85de-99086b264d55
-- title:
--   The norm commutes with reduction to a point
-- statement:
--   For $R\to S$ finite flat with $R$ noetherian and a pushout $S\otimes_RK=B$, the image of the norm of $x$ in $K$ is $N_{B/K}$ of the image of $x$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_f3.hex_6e.Def_WeilConjectures_PoincareDuality_TraceFKChartFiniteFlatNorm

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.TraceFK
open CategoryTheory
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.PoincareDuality.TraceFK.chartNorm_pointPushout {R S B : CommRingCat.{0}} [IsNoetherianRing R]
    {K : Type} [Field K] (f : R ⟶ S) (q : R ⟶ .of K) (r : S ⟶ B)
    (p : CommRingCat.of K ⟶ B) (h : IsPushout f q r p)
    (hfin : f.hom.Finite) (hflat : f.hom.Flat) (x : S) :
    let : Algebra R S := f.hom.toAlgebra
    let : Module.Finite R S := hfin
    let : Module.Flat R S := hflat
    let : Module.FinitePresentation R S := Module.finitePresentation_of_finite _ _
    let : Algebra K B := p.hom.toAlgebra
    q (chartFiniteFlatNorm x) = Algebra.norm K (r x) := by sorry
