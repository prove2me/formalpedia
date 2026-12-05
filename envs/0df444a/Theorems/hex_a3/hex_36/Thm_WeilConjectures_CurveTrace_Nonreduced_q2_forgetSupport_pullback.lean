-- Prove2me | Theorems.hex_a3.hex_36.Thm_WeilConjectures_CurveTrace_Nonreduced_q2_forgetSupport_pullback
-- name    : WeilConjectures.CurveTrace.Nonreduced.q2_forgetSupport_pullback
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T02:12:01.94488+00:00
-- url     : https://prove2.me/theorems/a3362c64-146d-5473-93a5-741dd503ab9c
-- title:
--   Forgetting supports commutes with compact pullback along a cartesian square
-- statement:
--   Let $k$ be algebraically closed, $j:X\to P$, $V:X'\to P'$ open immersions forming with $b:P'\to P$, $u:X'\to X$ a cartesian square, $p:P\to\operatorname{Spec}k$, $n\ge1$ invertible. For $z\in H^2(P,j_!\mu_n)$, $b^*$ of `forgetSupport j n z` equals `forgetSupport V n` of the compact pullback of $z$ (`q2CompactPullback`, base change $b^*j_!\cong V_!u^*$ followed by $\mu_n$-restriction).
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.2, p. 214; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 1.1.3–1.1.4, pp. 306–307. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d4.hex_f2.Def_WeilConjectures_CurveTrace_Nonreduced_Q2CompactPullback

open WeilConjectures WeilConjectures.CurveTrace
open WeilConjectures.CurveTrace.Nonreduced
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency false

theorem WeilConjectures.CurveTrace.Nonreduced.q2_forgetSupport_pullback {k : Type} [Field k] [IsAlgClosed k]
    {X P X' P' : Scheme.{0}} (j : X ⟶ P) [IsOpenImmersion j]
    (b : P' ⟶ P) (u : X' ⟶ X) (V : X' ⟶ P') [IsOpenImmersion V]
    (h : IsPullback u V j b) (p : P ⟶ Spec (.of k))
    (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0)
    [IsIso (muRestriction j n)] [IsIso (muRestriction V n)] (z : HcTwo j n) :
    pullbackCoeff b (betaMu b n) 2 (forgetSupport j n z) =
      forgetSupport V n (q2CompactPullback j b u V h n z) := by sorry
