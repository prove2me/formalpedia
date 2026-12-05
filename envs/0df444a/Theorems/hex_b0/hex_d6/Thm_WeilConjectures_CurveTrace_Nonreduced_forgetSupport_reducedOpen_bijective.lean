-- Prove2me | Theorems.hex_b0.hex_d6.Thm_WeilConjectures_CurveTrace_Nonreduced_forgetSupport_reducedOpen_bijective
-- name    : WeilConjectures.CurveTrace.Nonreduced.forgetSupport_reducedOpen_bijective
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T02:11:43.537319+00:00
-- url     : https://prove2.me/theorems/b0d6b80a-20c8-51b7-9a78-46b65acb8df8
-- title:
--   Forgetting supports is bijective in degree two on the reduced model of a curve
-- statement:
--   Let $k$ be algebraically closed, $j:X\to P$ an open immersion of dense image, $p$ proper with $pj$ of relative dimension $1$, and $n$ such that the restriction of $\mu_n$ along the reduced open immersion is an isomorphism. Then `forgetSupport` for the reduced open immersion $X_{\mathrm{red}}\to P_{\mathrm{red}}$ is bijective in degree $2$.
--   For an open immersion $j:X\to P$, `compactH j r` is the functor $F\mapsto H^r(P,j_!F)$; `HcTwo j n` is $H^2(P,j_!\mu_n)$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 1.1.3.1, p. 306; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.16.3, p. 220. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_f3.hex_9b.Def_AlgebraicGeometry_Scheme_Hom_EventualRelativeDimension
import Definitions.hex_2b.hex_74.Def_WeilConjectures_CurveTrace_Nonreduced_NonreducedCurveReduction

open WeilConjectures WeilConjectures.CurveTrace
open WeilConjectures.CurveTrace.Nonreduced
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open Topology Order

theorem WeilConjectures.CurveTrace.Nonreduced.forgetSupport_reducedOpen_bijective {k : Type} [Field k] [IsAlgClosed k]
    {X P : Scheme.{0}} (j : X ⟶ P) [IsOpenImmersion j]
    (p : P ⟶ Spec (.of k)) [IsProper p] (hdense : DenseRange j)
    (hCurve : (j ≫ p).HasRelativeDimension 1) (n : ℕ)
    [IsIso (muRestriction (reducedOpenMap j) n)] :
    Function.Bijective (forgetSupport (reducedOpenMap j) n) := by sorry
