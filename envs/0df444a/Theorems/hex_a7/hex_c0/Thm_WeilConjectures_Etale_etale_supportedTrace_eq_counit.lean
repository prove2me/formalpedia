-- Prove2me | Theorems.hex_a7.hex_c0.Thm_WeilConjectures_Etale_etale_supportedTrace_eq_counit
-- name    : WeilConjectures.Etale.etale_supportedTrace_eq_counit
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T12:14:18.188805+00:00
-- url     : https://prove2.me/theorems/a7c066de-434f-5630-a8a7-acce417c92fe
-- title:
--   The trace with supports of an étale map factored through a finite map is the adjunction counit (no flatness assumed)
-- statement:
--   Let $j:U\to P$ be an open immersion and $p:P\to Y$ a finite morphism such that $u=p\circ j$ is étale (no flatness of $p$ is assumed). For every abelian étale sheaf $F$ on $Y$, the counit $u_!u^*F\to F$ of the adjunction $u_!\dashv u^*$, precomposed with the identification `restrIsoPullback`, equals the isomorphism $u_!u^*F\cong p_*j_!u^*F$ (`shriekCompFiniteIso`) followed by the trace with supports $\operatorname{tr}_{j,p}(F)$ (`supportedTrace j p`).
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 6.2.11, p. 268, and Lemma 6.2.3.1, p. 264; Freitag–Kiehl, Étale Cohomology and the Weil Conjecture (Springer 1988), Chapter II, 1.1, p. 135. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_9d.hex_e8.Def_WeilConjectures_Etale_TraceFlatLocalSectionsHeavy
import Definitions.hex_6d.hex_78.Def_WeilConjectures_Etale_TraceFlatPieceHeavy2
import Definitions.hex_3b.hex_a4.Def_WeilConjectures_Etale_TraceFlatShriekFiniteCalcHeavy1
import Definitions.hex_20.hex_29.Def_WeilConjectures_Etale_TraceFlatShriekFiniteCalcHeavy3
import Definitions.hex_1c.hex_c7.Def_WeilConjectures_Etale_TraceFlatShriekFiniteCalcHeavy4
import Definitions.hex_55.hex_2e.Def_WeilConjectures_Etale_TraceFlatShriekFiniteGeneratorHeavy
import Definitions.hex_00.hex_0c.Def_WeilConjectures_Etale_TraceFlatShriekFiniteIsoHeavy5
import Definitions.hex_f2.hex_d3.Def_WeilConjectures_Etale_TraceFlatShriekFiniteSupportHeavy
import Definitions.hex_c2.hex_41.Def_WeilConjectures_Etale_TraceFlatSupportTraceHeavy
import Mathlib

set_option autoImplicit false
open WeilConjectures WeilConjectures.Etale
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale
open WeilConjectures.Etale.TraceFlat

theorem WeilConjectures.Etale.etale_supportedTrace_eq_counit
    {U P Y : Scheme.{0}} (j : U ⟶ P) (p : P ⟶ Y)
    [IsOpenImmersion j] [IsFinite p] [Etale (j ≫ p)] :
    ∀ F : SmallEtaleAbelianSheaf Y,
        (shriek (j ≫ p)).map ((restrIsoPullback (j ≫ p)).inv.app F) ≫
          (shriekAdj (j ≫ p)).counit.app F =
        (shriekCompFiniteIso j p).hom.app ((smallEtalePullback (j ≫ p)).obj F) ≫
          (supportedTrace j p).app F := by sorry
