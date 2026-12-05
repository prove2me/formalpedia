-- Prove2me | Theorems.hex_4f.hex_35.Thm_WeilConjectures_CurveTrace_Nonreduced_forgetSupport_bijective_of_dense_open_curve
-- name    : WeilConjectures.CurveTrace.Nonreduced.forgetSupport_bijective_of_dense_open_curve
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T02:11:34.700169+00:00
-- url     : https://prove2.me/theorems/4f352ec5-4bf2-5be4-8ecd-86f20a0771c3
-- title:
--   Forgetting supports is bijective in degree two for a dense open subset of a proper curve
-- statement:
--   Let $k$ be algebraically closed, $j:X\to P$ an open immersion of dense image, $c:P\to\operatorname{Spec}k$ proper with $\dim P\le1$, and $n$ such that the restriction $j^*\mu_{P,n}\to\mu_{X,n}$ is an isomorphism. Then the map $H^2(P,j_!\mu_{X,n})\to H^2(P,\mu_{P,n})$ induced by the counit $j_!j^*\to\mathrm{id}$ (`forgetSupport j n`) is bijective.
--   For an open immersion $j:X\to P$, `compactH j r` is the functor $F\mapsto H^r(P,j_!F)$; `HcTwo j n` is $H^2(P,j_!\mu_n)$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.16.3, p. 220; Exp. XVIII, 1.1.3.1, p. 306. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_2b.hex_74.Def_WeilConjectures_CurveTrace_Nonreduced_NonreducedCurveReduction

open WeilConjectures WeilConjectures.CurveTrace
open WeilConjectures.CurveTrace.Nonreduced
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale TopologicalSpace
open WeilConjectures.Etale

theorem WeilConjectures.CurveTrace.Nonreduced.forgetSupport_bijective_of_dense_open_curve {k : Type} [Field k] [IsAlgClosed k]
    {X P : Scheme.{0}} (j : X ⟶ P) [IsOpenImmersion j]
    (c : P ⟶ Spec (.of k)) [IsProper c]
    (hdim : topologicalKrullDim P ≤ 1) (hdense : DenseRange j)
    (n : ℕ) [IsIso (muRestriction j n)] :
    Function.Bijective (forgetSupport j n) := by sorry
