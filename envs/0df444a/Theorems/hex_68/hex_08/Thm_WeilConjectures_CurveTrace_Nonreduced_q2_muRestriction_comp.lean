-- Prove2me | Theorems.hex_68.hex_08.Thm_WeilConjectures_CurveTrace_Nonreduced_q2_muRestriction_comp
-- name    : WeilConjectures.CurveTrace.Nonreduced.q2_muRestriction_comp
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T00:37:48.7613+00:00
-- url     : https://prove2.me/theorems/68086784-86a9-52a2-8d59-fe4a63e60c97
-- title:
--   Restriction of $\mu_n$ is compatible with composition
-- statement:
--   Let $k$ be algebraically closed, $g:Z\to Y$, $f:Y\to X$, $c:X\to\operatorname{Spec}k$ and $n\ge1$ invertible. Then the identification $(fg)^*\cong g^*f^*$ followed by `muRestriction (g ≫ f) n` equals $g^*(\texttt{muRestriction }f\,n)$ followed by `muRestriction g n`.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. IX, Corollary 4.7, p. 24; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 1.1.3, p. 306. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_2b.hex_74.Def_WeilConjectures_CurveTrace_Nonreduced_NonreducedCurveReduction

open WeilConjectures WeilConjectures.CurveTrace
open WeilConjectures.CurveTrace.Nonreduced
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

theorem WeilConjectures.CurveTrace.Nonreduced.q2_muRestriction_comp {k : Type} [Field k] [IsAlgClosed k]
    {X Y Z : Scheme.{0}} (f : Y ⟶ X) (g : Z ⟶ Y) (c : X ⟶ Spec (.of k))
    (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0) :
    (smallEtalePullbackComp g f).inv.app (mu X n) ≫ muRestriction (g ≫ f) n =
      (smallEtalePullback g).map (muRestriction f n) ≫ muRestriction g n := by sorry
