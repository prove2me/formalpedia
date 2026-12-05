-- Prove2me | Theorems.hex_d0.hex_71.Thm_WeilConjectures_PoincareDuality_TraceFK_hfin_freeTerminal_HFinite
-- name    : WeilConjectures.PoincareDuality.TraceFK.hfin_freeTerminal_HFinite
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T20:09:33.251467+00:00
-- url     : https://prove2.me/theorems/d071a95e-ef6a-521d-a8f0-8920e1a2d207
-- title:
--   Finite cohomology maps after the terminal free-sheaf comparison
-- statement:
--   Let $f:Y\to X$ be finite, $G$ an abelian sheaf on $Y_{\text{ét}}$ and $q\in\mathbb N$. Under the identification of $H^q$ with $\operatorname{Ext}^q$ from the free sheaf on the terminal object, the map $H^q(X,f_*G)\to H^q(Y,G)$ of the finite morphism agrees with the isomorphism $H^q(X,f_*G)\cong H^q(Y,G)$ (`HFiniteEquiv`).
-- source:
--   Auxiliary step, of this formalization, in the proof of “The chart trace on a fibre class is the curve trace of the restricted class”, which follows E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter II, §1, Lemma 1.9 and the trace $S_{X/S}=S_{\mathbb A^d_S/S}\circ S_{X/\mathbb A^d_S}$ attached to an étale chart, pp. 140–141 (PDF pp. 156–157). E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter II, §1, reformulation of local acyclicity without henselizations: the image of $H^0$ of geometric fibres, its dual in $H^2_c$, and the trace, pp. 147–148 (PDF pp. 163–164). E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter I, Theorem 8.7 (1), p. 91 (PDF p. 107). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_7b.hex_c0.Def_WeilConjectures_Etale_FiniteCohomologyHeavy
import Definitions.hex_7a.hex_5b.Def_WeilConjectures_Etale_FiniteSplitResidueFieldsPolynomial
import Mathlib
import Definitions.hex_a8.hex_15.Def_WeilConjectures_HigherDirectImage_CurveResFinite

open WeilConjectures
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

theorem WeilConjectures.PoincareDuality.TraceFK.hfin_freeTerminal_HFinite {X Y : Scheme.{0}} (f : Y ⟶ X) [IsFinite f]
    (G : SmallEtaleAbelianSheaf Y) (q : ℕ)
    (y : SmallEtaleCohomology X ((smallEtalePushforward f).obj G) q) :
    HigherDirectImage.Res.hfin f G q
      (extPrecompIso (freeSheafTerminalIso (smallEtaleSiteTopology X)
        (termIsTerminal X)) ((smallEtalePushforward f).obj G) q y) =
    extPrecompIso (freeSheafTerminalIso (smallEtaleSiteTopology Y)
      (termIsTerminal Y)) G q (HFiniteEquiv f G q y) := by sorry
