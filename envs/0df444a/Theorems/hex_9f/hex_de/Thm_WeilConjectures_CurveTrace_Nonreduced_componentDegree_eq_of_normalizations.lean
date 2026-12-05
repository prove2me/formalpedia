-- Prove2me | Theorems.hex_9f.hex_de.Thm_WeilConjectures_CurveTrace_Nonreduced_componentDegree_eq_of_normalizations
-- name    : WeilConjectures.CurveTrace.Nonreduced.componentDegree_eq_of_normalizations
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T02:30:58.065135+00:00
-- url     : https://prove2.me/theorems/9fdee0a8-1ccc-5cf4-8d82-6294aef9b513
-- title:
--   The component degrees do not depend on the normalizations chosen
-- statement:
--   Let $k$ be algebraically closed, $j:X\to P$, $p:P\to\operatorname{Spec}k$, $D,E$ two choices of normalized components (`NormalizedComponents j p`: for each irreducible component of $X$ an integral curve finite over the reduction of $P$), $n\ge1$ invertible in $k$, $i$ an irreducible component of $X$ and $z\in H^2(P_{\mathrm{red}},\mu_n)$. Then the component degrees $\operatorname{deg}_i(z)$ computed with $D$ and with $E$ (`componentDegree`) are equal.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 1.1.3.2, p. 306; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. IX, Corollary 4.7, p. 24. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_9e.hex_c0.Def_WeilConjectures_CurveTrace_Nonreduced_NonreducedCurveCompactTraceHeavy
import Definitions.hex_4b.hex_5a.Def_WeilConjectures_Etale_CartanHeavy1
import Definitions.hex_fd.hex_a2.Def_WeilConjectures_Etale_CartanHeavy2
import Definitions.hex_23.hex_af.Def_WeilConjectures_Etale_EtalePointDataHeavy
import Definitions.hex_b5.hex_ad.Def_WeilConjectures_Etale_GaloisCechHeavy
import Definitions.hex_99.hex_1c.Def_WeilConjectures_GaloisCohomology_AmitsurComplexHeavy
import Definitions.hex_15.hex_85.Def_WeilConjectures_GaloisCohomology_InflationHeavy
import Mathlib

open WeilConjectures WeilConjectures.CurveTrace
open WeilConjectures.CurveTrace.Nonreduced
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.Etale

theorem WeilConjectures.CurveTrace.Nonreduced.componentDegree_eq_of_normalizations
    {k : Type} [Field k] [IsAlgClosed k] {X P : Scheme.{0}} {j : X ⟶ P}
    {p : P ⟶ Spec (.of k)} (D E : NormalizedComponents j p)
    (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0) (i : irreducibleComponents X)
    (z : (mu (reduction P) n).H 2) :
    componentDegree D n hn i z = componentDegree E n hn i z := by sorry
