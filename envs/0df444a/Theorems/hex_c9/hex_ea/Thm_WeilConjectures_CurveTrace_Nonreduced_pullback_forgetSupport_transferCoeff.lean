-- Prove2me | Theorems.hex_c9.hex_ea.Thm_WeilConjectures_CurveTrace_Nonreduced_pullback_forgetSupport_transferCoeff
-- name    : WeilConjectures.CurveTrace.Nonreduced.pullback_forgetSupport_transferCoeff
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T02:30:02.039332+00:00
-- url     : https://prove2.me/theorems/c9ea19f9-42d9-5f10-a8bb-8941ae8287d2
-- title:
--   The transfer coefficients are the pullback of forgetting supports
-- statement:
--   Let $k$ be algebraically closed, $u:X\to Y$, $j_Y:Y\to P$ open, $j:X\to Q$, $p:Q\to P$ with $pj=j_Yu$, $c:P\to\operatorname{Spec}k$, $n\ge1$ invertible. Then $(pj)^*$ of the map $j_{Y!}\mu_{Y,n}\to\mu_{P,n}$ forgetting supports, followed by the restriction $(pj)^*\mu_{P,n}\to\mu_{X,n}$, equals `transferCoeff u jY j p h n`.
--   `transferCoeff u jY j p h n` is the coefficient map $(pj)^*j_{Y!}\mu_{Y,n}\to\mu_{X,n}$ of the transfer, for $pj=j_Yu$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 1.1.1, p. 305; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. IX, Corollary 4.7, p. 24. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_bb.hex_a2.Def_WeilConjectures_CurveTrace_Nonreduced_CompactTransfer

open WeilConjectures WeilConjectures.CurveTrace
open WeilConjectures.CurveTrace.Nonreduced
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

theorem WeilConjectures.CurveTrace.Nonreduced.pullback_forgetSupport_transferCoeff {k : Type} [Field k] [IsAlgClosed k] {X Y Q P : Scheme.{0}}
    (u : X ⟶ Y) (jY : Y ⟶ P) [IsOpenImmersion jY] (j : X ⟶ Q) (p : Q ⟶ P) (h : j ≫ p = u ≫ jY)
    (c : P ⟶ Spec (.of k)) (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0) [IsIso (muRestriction jY n)] :
    (smallEtalePullback (j ≫ p)).map ((shriek jY).map ((asIso (muRestriction jY n)).inv ≫
        ((restrIsoPullback jY).app (mu P n)).inv) ≫ (shriekAdj jY).counit.app (mu P n)) ≫
      muRestriction (j ≫ p) n = transferCoeff u jY j p h n := by sorry
