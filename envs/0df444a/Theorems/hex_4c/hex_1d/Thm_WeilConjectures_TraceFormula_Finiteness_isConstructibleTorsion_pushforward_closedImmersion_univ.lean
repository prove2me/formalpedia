-- Prove2me | Theorems.hex_4c.hex_1d.Thm_WeilConjectures_TraceFormula_Finiteness_isConstructibleTorsion_pushforward_closedImmersion_univ
-- name    : WeilConjectures.TraceFormula.Finiteness.isConstructibleTorsion_pushforward_closedImmersion_univ
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-05T14:54:18.178489+00:00
-- url     : https://prove2.me/theorems/4c1db6b6-5bfc-5eff-92e0-1f8eb0061218
-- title:
--   Pushforward along a closed immersion preserves constructible torsion sheaves
-- statement:
--   Let $i:Z\to X$ be a closed immersion with $X$ locally Noetherian, and $G$ a constructible torsion abelian sheaf on the small étale site of $Z$. Then $i_*G$ is a constructible torsion sheaf on the small étale site of $X$.
-- source:
--   The Stacks Project, Étale Cohomology, Lemma 59.73.9 (Tag 095R) and Lemma 59.55.3 (Tag 0959). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_ac.hex_32.Def_FiniteFields_Etale_ConstructibleSerre
import Definitions.hex_0e.hex_e5.Def_FiniteFields_Etale_FiniteLocalSystems
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_31.hex_d8.Def_FiniteFields_Etale_Stratification
import Definitions.hex_ed.hex_85.Def_WeilConjectures_Etale_FiniteBaseChangeHeavy
import Definitions.hex_1f.hex_2b.Def_WeilConjectures_TraceFormula_FinitenessFiniteClosed
import Definitions.hex_8b.hex_d2.Def_WeilConjectures_TraceFormula_FinitenessFiniteClosedHeavy

set_option autoImplicit false
open WeilConjectures.TraceFormula.Finiteness
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Topology
open WeilConjectures.Etale
universe u

theorem WeilConjectures.TraceFormula.Finiteness.isConstructibleTorsion_pushforward_closedImmersion_univ  {Z X : Scheme.{u}}
    [IsLocallyNoetherian X] (i : Z ⟶ X) [IsClosedImmersion i] {G : SmallEtaleAbelianSheaf Z}
    (hG : IsConstructibleTorsion G) :
    IsConstructibleTorsion ((smallEtalePushforward i).obj G) := by sorry
