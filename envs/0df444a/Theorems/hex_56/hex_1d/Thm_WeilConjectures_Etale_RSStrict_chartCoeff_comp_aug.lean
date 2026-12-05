-- Prove2me | Theorems.hex_56.hex_1d.Thm_WeilConjectures_Etale_RSStrict_chartCoeff_comp_aug
-- name    : WeilConjectures.Etale.RSStrict.chartCoeff_comp_aug
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T02:33:42.570382+00:00
-- url     : https://prove2.me/theorems/561d5207-3e67-5b9e-ae09-ea7807b8f965
-- title:
--   Chart coefficients followed by the augmentation
-- statement:
--   Let $u:X\to V$, $\iota:V\to Y$ an open immersion, $j:X\to Q$, $p:Q\to Y$ with $p\circ j=\iota\circ u$, and $M$ an abelian group. The chart coefficient map $M_X\to(p\circ j)^*\iota_!M_V$ (Lean `chartCoeff`) followed by $(p\circ j)^*$ of the augmentation $\iota_!M_V\to M_Y$ is the inverse of the canonical isomorphism $(p\circ j)^*M_Y\cong M_X$.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_94.hex_38.Def_WeilConjectures_CurveTrace_Nonreduced_HigherFibreClass

open WeilConjectures WeilConjectures.Etale WeilConjectures.CurveTrace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK
open WeilConjectures.CurveTrace.Nonreduced

theorem WeilConjectures.Etale.RSStrict.chartCoeff_comp_aug {X Q V Y : Scheme.{0}} (u : X ⟶ V)
    (ι : V ⟶ Y) [IsOpenImmersion ι] (j : X ⟶ Q) (p : Q ⟶ Y)
    (h : j ≫ p = u ≫ ι) (M : Ab.{1}) :
    chartCoeff u ι j p h M ≫ (smallEtalePullback (j ≫ p)).map (etaleAug ι M) =
      (constIso (j ≫ p) M).inv := by sorry
