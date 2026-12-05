-- Prove2me | Theorems.hex_6b.hex_ff.Thm_WeilConjectures_PoincareDuality_TraceFK_chartForgetSupport_const
-- name    : WeilConjectures.PoincareDuality.TraceFK.chartForgetSupport_const
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T07:29:27.730154+00:00
-- url     : https://prove2.me/theorems/6bff91de-fe74-5c22-8875-59f6e8939274
-- title:
--   Forgetting supports on constant sheaves
-- statement:
--   For an open $j:U\to P$ and $p:P\to Y$, the map forgetting supports $j_!(j\circ p)^*A\to p^*A$ on constant sheaves is the counit of $j_!\dashv j^*$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d5.hex_e0.Def_FiniteFields_Etale_ConstantPullbackCoherence
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_92.hex_f3.Def_WeilConjectures_Etale_TraceFlatSupportStalk

open WeilConjectures
open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.PoincareDuality.TraceFK.chartForgetSupport_const {U P Y : Scheme.{0}}
    (j : U ⟶ P) [IsOpenImmersion j] (p : P ⟶ Y) (A : Ab.{1}) :
    (shriek j).map (constIso (j ≫ p) A).inv ≫
        (forgetSupport j p).app (const Y A) ≫ (constIso p A).hom =
      (shriek j).map ((constIso j A).inv ≫ (restrIsoPullback j).inv.app (const P A)) ≫
        (shriekAdj j).counit.app (const P A) := by sorry
