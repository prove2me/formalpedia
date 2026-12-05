-- Prove2me | Theorems.hex_80.hex_6b.Thm_WeilConjectures_CurveTrace_Nonreduced_refinementLeray_reading
-- name    : WeilConjectures.CurveTrace.Nonreduced.refinementLeray_reading
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T07:24:56.893541+00:00
-- url     : https://prove2.me/theorems/806bd39e-96d3-5617-b8cc-a1d6adbc0a62
-- title:
--   Reading a refinement of a finite model through the relative Leray identification
-- statement:
--   Let $k$ be algebraically closed, $j_{\bar X}:X\to\bar X$, $j:X\to Q$ open immersions forming a cartesian square with a finite $r:\bar X\to Q$ (over $1_X$), $p:Q\to Y$ finite, $q:Q\to\operatorname{Spec}k$, $c=qr$, $\zeta$ a primitive $n$-th root of unity, $z\in H^2_c(X,\mu_n)$. Transporting $z$ to constant coefficients by $\varphi_\zeta^{-1}$, applying the relative Leray identification for the refinement (`refinementRelativeLerayConst`), forgetting supports along $j_{\bar X}$ and returning by $\varphi_\zeta$ gives $r^*(\texttt{forgetSupport }j\,n\,z)$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.2, p. 214; Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 59.55.2 (tag 03QP), p. 83; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. IX, 3.2, p. 18, and Corollary 4.7, p. 24. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_3e.hex_d9.Def_WeilConjectures_Etale_FinPointRadHeavy
import Definitions.hex_7a.hex_5b.Def_WeilConjectures_Etale_FiniteSplitResidueFieldsPolynomial
import Definitions.hex_ea.hex_4b.Def_WeilConjectures_PoincareDuality_TraceFKRefinementRelativeCurveHeavy
import Mathlib
import Definitions.hex_2b.hex_74.Def_WeilConjectures_CurveTrace_Nonreduced_NonreducedCurveReduction

open WeilConjectures WeilConjectures.CurveTrace
open WeilConjectures.CurveTrace.Nonreduced
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.PoincareDuality.TraceFK (refinementRelativeLerayConst)

theorem WeilConjectures.CurveTrace.Nonreduced.refinementLeray_reading {k : Type} [Field k] [IsAlgClosed k] {X Q Xb Y : Scheme.{0}}
    (jXb : X ⟶ Xb) (j : X ⟶ Q) [IsOpenImmersion jXb] [IsOpenImmersion j] {r : Xb ⟶ Q}
    (h : IsPullback (𝟙 X) jXb j r) (p : Q ⟶ Y) [IsFinite r] [IsFinite p]
    (q : Q ⟶ Spec (.of k)) (c : Xb ⟶ Spec (.of k)) (hc : r ≫ q = c)
    (n : ℕ) [NeZero n] {ζ : k} (hζ : IsPrimitiveRoot ζ n) [IsIso (muRestriction j n)] (z : HcTwo j n) :
    Sheaf.H.map (phi c n hζ) 2
      (Sheaf.H.map ((shriek jXb).map ((constIso jXb (ZN n)).inv ≫
          (restrIsoPullback jXb).inv.app (const Xb (ZN n))) ≫ (shriekAdj jXb).counit.app (const Xb (ZN n))) 2
        (refinementRelativeLerayConst jXb j h p (ZN n) 2
          (Sheaf.H.map ((shriek j).map (inv (phi (j ≫ q) n hζ))) 2 z))) =
      pullbackCoeff r (betaMu r n) 2 (forgetSupport j n z) := by sorry
