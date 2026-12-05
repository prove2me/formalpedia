-- Prove2me | Theorems.hex_88.hex_97.Thm_WeilConjectures_Etale_TraceFlat_shriekCompFiniteMap_transpose
-- name    : WeilConjectures.Etale.TraceFlat.shriekCompFiniteMap_transpose
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T14:21:13.090976+00:00
-- url     : https://prove2.me/theorems/88974dd3-155e-568b-b58c-1cbe6f35b08e
-- title:
--   The comparison $(f\circ a)_!\to f_*a_!$ is the adjoint of the graph unit
-- statement:
--   Let $a:V\to C$ be étale, $f:C\to X$ finite with $f\circ a$ étale (universe $0$). For every abelian sheaf $G$ on $V_{ét}$, the unit $G\to(f\circ a)^{*}(f\circ a)_!G$ followed by $(f\circ a)^{*}$ of the comparison map equals the graph unit $G\to(f\circ a)^{*}f_*a_!G$.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_3e.hex_d9.Def_WeilConjectures_Etale_FinPointRadHeavy
import Definitions.hex_7a.hex_5b.Def_WeilConjectures_Etale_FiniteSplitResidueFieldsPolynomial
import Definitions.hex_c5.hex_71.Def_WeilConjectures_Etale_TraceFlatShriekFiniteMapHeavy
import Mathlib

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.TraceFlat
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
variable {V C X : Scheme.{0}} (a : V ⟶ C) [Etale a] (f : C ⟶ X) [IsFinite f]
  [Etale (a ≫ f)]
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.TraceFlat.shriekCompFiniteMap_transpose (G : SmallEtaleAbelianSheaf V) :
    ((shriekAdj (a ≫ f)).ofNatIsoRight (restrIsoPullback (a ≫ f))).unit.app G ≫
      (smallEtalePullback (a ≫ f)).map ((shriekCompFiniteMap a f).app G) =
      (shriekCompFiniteUnit a f).app G := by sorry
