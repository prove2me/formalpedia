-- Prove2me | Theorems.hex_c3.hex_6c.Thm_WeilConjectures_CurveTrace_globalSections_baseChange_square
-- name    : WeilConjectures.CurveTrace.globalSections_baseChange_square
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T20:46:45.841448+00:00
-- url     : https://prove2.me/theorems/c36c411c-d9e4-5845-80de-90325a89b29a
-- title:
--   Global sections and the base change map
-- statement:
--   For a cartesian square $Y'=Y\times_XX'$ (universe $0$) and $G$ on $Y_{ét}$: identifying $\Gamma(X,f_*G)\cong\Gamma(Y,G)$, pulling back along $g$ and applying the base change map equals pulling back along $g'$ and identifying $\Gamma(X',f'_*g'^{*}G)\cong\Gamma(Y',g'^{*}G)$.
--
--   **Formalization Note.** The statement file carries a local limit `set_option maxHeartbeats 600000`.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_65.hex_26.Def_WeilConjectures_CurveTrace_PerfectGodementPullbackSections
import Definitions.hex_8b.hex_13.Def_WeilConjectures_CurveTrace_PerfectPointGlobalSections

open WeilConjectures
open WeilConjectures.CurveTrace
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X Y X' Y' : Scheme.{0}} {f : Y ⟶ X} {g : X' ⟶ X}
  {f' : Y' ⟶ X'} {g' : Y' ⟶ Y} (h : IsPullback g' f' f g)
  (G : SmallEtaleAbelianSheaf Y)
set_option maxHeartbeats 600000

theorem WeilConjectures.CurveTrace.globalSections_baseChange_square :
    (pushforwardGlobalSectionsIso f G).hom ≫
      (Godement.sectionsPullback g).app ((smallEtalePushforward f).obj G) ≫
        CompactSupportModel.sectionsFunctor.map ((bcMap h).app G) =
    (Godement.sectionsPullback g').app G ≫
      (pushforwardGlobalSectionsIso f' ((smallEtalePullback g').obj G)).hom := by sorry
