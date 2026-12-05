-- Prove2me | Theorems.hex_ab.hex_ed.Thm_WeilConjectures_Etale_RSStrict_chartTransfer_aug
-- name    : WeilConjectures.Etale.RSStrict.chartTransfer_aug
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T12:11:47.236578+00:00
-- url     : https://prove2.me/theorems/abed6869-aa40-5375-adc0-007a9dce685d
-- title:
--   The transfer with supports along a chart, read after the augmentation
-- statement:
--   Let $u:X\to V$, $\iota:V\to Y$ an open immersion, $j:X\to Q$ an open immersion, $p:Q\to Y$ finite with $p\circ j=\iota\circ u$ flat and locally of finite presentation, $M$ an abelian group and $z\in H^2(Q,j_!M_X)$. The transfer with supports $H^2(Q,j_!(p\circ j)^*F)\to H^2(Y,F)$ of the class $z$ pushed by the chart coefficients (with $F=\iota_!M_V$), followed by the augmentation $\iota_!M_V\to M_Y$, equals the image of $z$ under $H^2(Q,j_!M)\cong H^2(Y,p_*j_!M)$ and the finite trace $p_*j_!M\to M_Y$.
-- source:
--   E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter I, §8, trace maps for finite flat morphisms, p. 80 (PDF p. 96). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_8a.hex_3b.Def_WeilConjectures_CurveTrace_Nonreduced_CompactTransferHeavy
import Definitions.hex_9d.hex_e8.Def_WeilConjectures_Etale_TraceFlatLocalSectionsHeavy
import Definitions.hex_6d.hex_78.Def_WeilConjectures_Etale_TraceFlatPieceHeavy2
import Definitions.hex_a4.hex_9e.Def_WeilConjectures_PoincareDuality_TraceFKQfTraceConstZeroReadbackHeavy
import Mathlib
import Definitions.hex_94.hex_38.Def_WeilConjectures_CurveTrace_Nonreduced_HigherFibreClass

open WeilConjectures WeilConjectures.Etale WeilConjectures.CurveTrace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK
open WeilConjectures.CurveTrace.Nonreduced

theorem WeilConjectures.Etale.RSStrict.chartTransfer_aug {X Q V Y : Scheme.{0}} (u : X ⟶ V)
    (ι : V ⟶ Y) [IsOpenImmersion ι] (j : X ⟶ Q) [IsOpenImmersion j]
    (p : Q ⟶ Y) [IsFinite p] [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)]
    (h : j ≫ p = u ≫ ι) (M : Ab.{1}) (z : ((shriek j).obj (const X M)).H 2) :
    Sheaf.H.map (etaleAug ι M) 2
        (compactTransfer j p ((shriek ι).obj (const V M))
          ((compactH j 2).map (chartCoeff u ι j p h M) z)) =
      Sheaf.H.map (openFiniteConstTrace j p M) 2
        ((HFiniteEquiv p ((shriek j).obj (const X M)) 2).symm z) := by sorry
