-- Prove2me | Theorems.hex_4f.hex_44.Thm_WeilConjectures_CurveTrace_Nonreduced_q2_muRestriction_square
-- name    : WeilConjectures.CurveTrace.Nonreduced.q2_muRestriction_square
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T02:11:46.050987+00:00
-- url     : https://prove2.me/theorems/4f446783-5ca2-53de-a388-08c9740bca0d
-- title:
--   Restriction of $\mu_n$ along the two paths of a commutative square
-- statement:
--   Let $k$ be algebraically closed, $j:U\to P$, $i:P'\to P$, $u:U'\to U$, $j':U'\to P'$ with $ij'=ju$, $p:P\to\operatorname{Spec}k$ and $n\ge1$ invertible. Then the restrictions of $\mu_{P,n}$ to $U'$ along $i\circ j'$ and along $j\circ u$ agree through the identification $j'^*i^*\cong u^*j^*$ (`sqPullIso`).
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.2, p. 214; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 1.1.3, p. 306. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_2b.hex_74.Def_WeilConjectures_CurveTrace_Nonreduced_NonreducedCurveReduction

open WeilConjectures WeilConjectures.CurveTrace
open WeilConjectures.CurveTrace.Nonreduced
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (sqPullIso)
set_option backward.isDefEq.respectTransparency false

theorem WeilConjectures.CurveTrace.Nonreduced.q2_muRestriction_square {k : Type} [Field k] [IsAlgClosed k]
    {U P U' P' : Scheme.{0}} (j : U ⟶ P) (i : P' ⟶ P) (u : U' ⟶ U) (j' : U' ⟶ P')
    (h : j' ≫ i = u ≫ j) (p : P ⟶ Spec (.of k))
    (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0) :
    (sqPullIso j i j' u h).hom.app (mu P n) ≫
      (smallEtalePullback j').map (muRestriction i n) ≫ muRestriction j' n =
      (smallEtalePullback u).map (muRestriction j n) ≫ muRestriction u n := by sorry
