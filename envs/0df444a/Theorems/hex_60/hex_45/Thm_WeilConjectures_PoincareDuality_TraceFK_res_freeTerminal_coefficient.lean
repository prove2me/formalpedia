-- Prove2me | Theorems.hex_60.hex_45.Thm_WeilConjectures_PoincareDuality_TraceFK_res_freeTerminal_coefficient
-- name    : WeilConjectures.PoincareDuality.TraceFK.res_freeTerminal_coefficient
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T18:00:36.063155+00:00
-- url     : https://prove2.me/theorems/604535ba-6ad6-5a13-9196-74b50dad2186
-- title:
--   Restriction and change of coefficients
-- statement:
--   Restriction $H^q(X,F)\to H^q(Y,f^*F)$ followed by $\alpha:f^*F\to G$ is the pullback map with coefficients $\alpha$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_59.hex_ed.Def_WeilConjectures_Etale_FreeTerminal
import Definitions.hex_81.hex_19.Def_WeilConjectures_Etale_GabberRestriction

open WeilConjectures
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

theorem WeilConjectures.PoincareDuality.TraceFK.res_freeTerminal_coefficient {X Y : Scheme.{0}} (f : Y ⟶ X)
    (F : SmallEtaleAbelianSheaf X) (G : SmallEtaleAbelianSheaf Y)
    (α : (smallEtalePullback f).obj F ⟶ G) (q : ℕ)
    (y : SmallEtaleCohomology X F q) :
    (GabberAffine.res f F q
      (extPrecompIso (freeSheafTerminalIso (smallEtaleSiteTopology X)
        (termIsTerminal X)) F q y)).comp (Ext.mk₀ α) (add_zero q) =
    extPrecompIso (freeSheafTerminalIso (smallEtaleSiteTopology Y)
      (termIsTerminal Y)) G q
      (pullbackCoeff f ((smallEtalePullbackPushforwardAdjunction f).homEquiv F G α) q y) := by sorry
