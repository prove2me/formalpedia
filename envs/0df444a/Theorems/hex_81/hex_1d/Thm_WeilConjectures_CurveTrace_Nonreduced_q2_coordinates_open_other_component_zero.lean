-- Prove2me | Theorems.hex_81.hex_1d.Thm_WeilConjectures_CurveTrace_Nonreduced_q2_coordinates_open_other_component_zero
-- name    : WeilConjectures.CurveTrace.Nonreduced.q2_coordinates_open_other_component_zero
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T02:31:08.109711+00:00
-- url     : https://prove2.me/theorems/811d20c8-ede7-5619-bf90-427b411629c0
-- title:
--   Classes supported in one component have zero coordinate on the other components
-- statement:
--   Let $D$ be a trace construction for a curve $X$ (compactified by $j:X\to P$) over an algebraically closed $k$, $n$ invertible, $i\ne r$ two irreducible components and $U\subset X$ an open contained in $i$. For $z\in H^2(P,(jU)_!\mu_n)$, the $r$-th coordinate of the image of $z$ in $H^2_c(X,\mu_n)$ is $0$.
--   A `Construction j p n hn` packages the data defining the trace $\operatorname{Tr}_X:H^2_c(X,\mu_n)\to\mathbb Z/n$ of a curve $X$ over an algebraically closed field $k$ (compactified by $(j,p)$): the identification of $H^2_c$ with $(\mathbb Z/n)^{c}$ over the irreducible components, and the multiplicities.
--   `q2OpenSheafMap u j n` is the inclusion $(ju)_!\mu_n\to j_!\mu_n$ of compactly supported Kummer coefficients along an open immersion $u$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 1.1.3–1.1.4, pp. 306–307; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.2, p. 214. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_9e.hex_c0.Def_WeilConjectures_CurveTrace_Nonreduced_NonreducedCurveCompactTraceHeavy
import Definitions.hex_4b.hex_5a.Def_WeilConjectures_Etale_CartanHeavy1
import Definitions.hex_fd.hex_a2.Def_WeilConjectures_Etale_CartanHeavy2
import Definitions.hex_23.hex_af.Def_WeilConjectures_Etale_EtalePointDataHeavy
import Definitions.hex_b5.hex_ad.Def_WeilConjectures_Etale_GaloisCechHeavy
import Definitions.hex_99.hex_1c.Def_WeilConjectures_GaloisCohomology_AmitsurComplexHeavy
import Definitions.hex_15.hex_85.Def_WeilConjectures_GaloisCohomology_InflationHeavy
import Mathlib
import Definitions.hex_e2.hex_6c.Def_WeilConjectures_CurveTrace_Nonreduced_Q2OpenSheafMap

open WeilConjectures WeilConjectures.CurveTrace
open WeilConjectures.CurveTrace.Nonreduced
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology FiniteFields.Etale
open WeilConjectures.Etale

theorem WeilConjectures.CurveTrace.Nonreduced.q2_coordinates_open_other_component_zero
    {k : Type} [Field k] [IsAlgClosed k] {X P : Scheme.{0}}
    {j : X ⟶ P} [IsOpenImmersion j] {p : P ⟶ Spec (.of k)}
    {n : ℕ} [NeZero n] {hn : (n : k) ≠ 0}
    (D : Construction j p n hn) (i r : irreducibleComponents X) (hir : i ≠ r)
    (U : X.Opens) (hSub : (U : Set X) ⊆ (i : Set X))
    [IsIso (muRestriction U.ι n)] (z : HcTwo (U.ι ≫ j) n) :
    coordinates D (Sheaf.H.map (q2OpenSheafMap U.ι j n) 2 z) r = 0 := by sorry
