-- Prove2me | Theorems.hex_83.hex_12.Thm_WeilConjectures_PoincareDuality_TraceFK_chartSupportedH_eq_transfer
-- name    : WeilConjectures.PoincareDuality.TraceFK.chartSupportedH_eq_transfer
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T20:31:26.148908+00:00
-- url     : https://prove2.me/theorems/83124baa-0595-57c5-8ae5-577265e3e462
-- title:
--   For a finite flat model, the transfer with supports is the ordinary transfer after forgetting supports
-- statement:
--   Let $j:U\to P$ be an open immersion and $p:P\to Y$ finite, flat and locally of finite presentation, $A$ an abelian group and $m\in\mathbb N$. For $z\in H^m(P,j_!(j\circ p)^*A_Y)$, applying the trace with supports $p_*j_!(j\circ p)^*A\to A$ to $z$ (through $H^m(Y,p_*-)\cong H^m(P,-)$) gives the ordinary transfer of the flat finite trace applied to the image of $z$ after forgetting supports and identifying $p^*A_Y=A_P$.
-- source:
--   Auxiliary step, of this formalization, in the proof of “Global (Var 3) for the generator traces”, which follows SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 2.9 b)–c), pp. 359–360 (condition (Var 3), $e=0$); Freitag–Kiehl, Étale Cohomology and the Weil Conjecture (Springer 1988), II 1.11, p. 143. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_e4.hex_d4.Def_WeilConjectures_Etale_TraceFlatClopenRankHeavy
import Definitions.hex_6c.hex_fe.Def_WeilConjectures_Etale_TraceFlatDegreeZeroHeavy1
import Definitions.hex_01.hex_32.Def_WeilConjectures_Etale_TraceFlatDegreeZeroHeavy2
import Definitions.hex_9d.hex_e8.Def_WeilConjectures_Etale_TraceFlatLocalSectionsHeavy
import Definitions.hex_48.hex_e8.Def_WeilConjectures_Etale_TraceFlatSiteRankHeavy
import Definitions.hex_c2.hex_41.Def_WeilConjectures_Etale_TraceFlatSupportTraceHeavy
import Mathlib

open WeilConjectures
open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.PoincareDuality.TraceFK.chartSupportedH_eq_transfer {U P Y : Scheme.{0}}
    (j : U ⟶ P) [IsOpenImmersion j] (p : P ⟶ Y)
    [IsFinite p] [Flat p] [LocallyOfFinitePresentation p] (A : Ab.{1}) (m : ℕ)
    (z : ((shriek j).obj ((smallEtalePullback (j ≫ p)).obj (const Y A))).H m) :
    let G := (shriek j).obj ((smallEtalePullback (j ≫ p)).obj (const Y A))
    let a := (forgetSupport j p).app (const Y A)
    Sheaf.H.map ((supportedTrace j p).app (const Y A)) m ((HFiniteEquiv p G m).symm z) =
      transferH p (finiteFlatTrace p) A m (Sheaf.H.map (a ≫ (constIso p A).hom) m z) := by sorry
