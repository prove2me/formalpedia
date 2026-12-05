-- Prove2me | Theorems.hex_d5.hex_0b.Thm_WeilConjectures_Etale_RfShriek_isTorsionSheaf_shriek
-- name    : WeilConjectures.Etale.RfShriek.isTorsionSheaf_shriek
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T08:59:37.567476+00:00
-- url     : https://prove2.me/theorems/d50bebea-8d68-5d02-9e60-09b0a9e386eb
-- title:
--   Extension by zero preserves torsion sheaves
-- statement:
--   For an étale $j:U\to X$ (universe $0$) and a torsion abelian sheaf $F$ on $U_{ét}$, $j_!F$ is a torsion sheaf.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 70.3 (tag 03S5): for $j:U\to X$ étale, $(j_!F)_{\bar x}=\bigoplus_{j(\bar u)=\bar x}F_{\bar u}$, p. 114. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_2a.hex_ae.Def_WeilConjectures_Etale_HenselianGlobalSections

open WeilConjectures WeilConjectures.Etale
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.Etale.HenselPair
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

theorem WeilConjectures.Etale.RfShriek.isTorsionSheaf_shriek {U X : Scheme.{0}} (j : U ⟶ X) [Etale j]
    {F : SmallEtaleAbelianSheaf U} (hF : IsTorsionSheaf F) :
    IsTorsionSheaf ((shriek j).obj F) := by sorry
