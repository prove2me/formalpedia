-- Prove2me | Theorems.hex_94.hex_38.Thm_WeilConjectures_PoincareDuality_TraceFK_curve_projectiveFibreClass_res
-- name    : WeilConjectures.PoincareDuality.TraceFK.curve_projectiveFibreClass_res
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T20:10:08.486764+00:00
-- url     : https://prove2.me/theorems/9438d536-8e3c-5b34-a2db-c178cdabb2eb
-- title:
--   Restriction to the projective fibre respects the normalization by the terminal free sheaf
-- statement:
--   Let $v:\mathbb P^1_\Omega\to\mathbb P^1_A$ ($\Omega$ algebraically closed) and $m>0$. For $t\in H^2(\mathbb P^1_A,\mathbb Z/m)$, restricting along $v$ the class of $t$ in $\operatorname{Ext}^2$ from the free sheaf on the terminal object equals the fibre class of the pulled-back class $v^*t$.
-- source:
--   Auxiliary step, of this formalization, in the proof of “The chart trace on a fibre class is the curve trace of the restricted class”, which follows E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter II, §1, Lemma 1.9 and the trace $S_{X/S}=S_{\mathbb A^d_S/S}\circ S_{X/\mathbb A^d_S}$ attached to an étale chart, pp. 140–141 (PDF pp. 156–157). E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter II, §1, reformulation of local acyclicity without henselizations: the image of $H^0$ of geometric fibres, its dual in $H^2_c$, and the trace, pp. 147–148 (PDF pp. 163–164). E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter I, Theorem 8.7 (1), p. 91 (PDF p. 107). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_62.hex_22.Def_WeilConjectures_PoincareDuality_TraceFKRelativeCurveTransferClass

open WeilConjectures WeilConjectures.PoincareDuality WeilConjectures.HigherDirectImage
open WeilConjectures.PoincareDuality.TraceFK
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.Etale.TraceFlat WeilConjectures.Etale.GabberAffine
open WeilConjectures.HigherDirectImage.Curve

theorem WeilConjectures.PoincareDuality.TraceFK.curve_projectiveFibreClass_res {A Ω : Type} [CommRing A] [Field Ω] [IsAlgClosed Ω]
    (v : P1 Ω ⟶ P1 A) (m : ℕ) [NeZero m] (t : (constZN (P1 A) m).H 2) :
    res v (constZN (P1 A) m) 2
      (extPrecompIso (freeSheafTerminalIso _ (termIsTerminal (P1 A)))
        (constZN (P1 A) m) 2 t) =
    projectiveFibreClass v m (pullbackCoeff v (betaConst v (ZN.{0} m)) 2 t) := by sorry
