-- Prove2me | Theorems.hex_9e.hex_89.Thm_WeilConjectures_Etale_equivZero_pullbackCoeff
-- name    : WeilConjectures.Etale.equivZero_pullbackCoeff
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T19:16:28.995164+00:00
-- url     : https://prove2.me/theorems/9e8909b8-63f3-5a5b-9027-c275631f342a
-- title:
--   Pullback in degree zero is restriction of sections
-- statement:
--   Under $H^0(Y,F)\simeq F(Y)$, the pullback $H^0(Y,F)\to H^0(Y',G)$ given by $\beta:F\to g_*G$ sends a section $s$ to the restriction to $Y'$ of $\beta(s)$.
-- source:
--   Auxiliary lemma of this formalization (étale cohomology, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_33.hex_fa.Def_FiniteFields_Etale_ConstantPullback
import Definitions.hex_d5.hex_e0.Def_FiniteFields_Etale_ConstantPullbackCoherence
import Definitions.hex_e8.hex_64.Def_FiniteFields_Etale_ExactPullback
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_28.hex_6e.Def_FiniteFields_Etale_SitesComplement
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_3d.hex_df.Def_WeilConjectures_Etale_PullbackCoeff
import Definitions.hex_29.hex_9d.Def_WeilConjectures_Etale_PullbackCoeffComplement
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

open WeilConjectures
open WeilConjectures.Etale
open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale Opposite
set_option backward.isDefEq.respectTransparency.types false
variable {Y Y' : Scheme.{0}} (g : Y' ⟶ Y)

theorem WeilConjectures.Etale.equivZero_pullbackCoeff {F : SmallEtaleAbelianSheaf Y} {G : SmallEtaleAbelianSheaf Y'}
    (β : F ⟶ (smallEtalePushforward g).obj G) {T : SmallEtaleSite Y} (hT : IsTerminal T)
    {T' : SmallEtaleSite Y'} (hT' : IsTerminal T') (u : T' ⟶ (smallEtaleBaseChange g).obj T)
    (e : F.H 0) :
    Sheaf.H.equiv₀ G hT' (pullbackCoeff g β 0 e) =
      G.obj.map u.op (β.hom.app (op T) (Sheaf.H.equiv₀ F hT e)) := by sorry
