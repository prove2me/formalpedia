-- Prove2me | Theorems.hex_8b.hex_56.Thm_WeilConjectures_TraceFormula_Finiteness_isFiniteLocallyConstant_closedStratification
-- name    : WeilConjectures.TraceFormula.Finiteness.isFiniteLocallyConstant_closedStratification
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-05T14:54:18.754066+00:00
-- url     : https://prove2.me/theorems/8b564f5e-37ad-57b4-b76a-ec2bbecbcc79
-- title:
--   Pushforward along a closed immersion is finite locally constant on the induced stratification
-- statement:
--   Let $i:Z\to X$ be a closed immersion with $X$ Noetherian, $S$ a constructible stratification of $Z$, and $G$ an abelian sheaf on the small étale site of $Z$ whose restriction to every stratum of $S$ is finite locally constant. Then the restriction of $i_*G$ to every stratum of the stratification of $X$ formed by the strata of $S$ and the complement of $Z$ is finite locally constant.
-- source:
--   The Stacks Project, Étale Cohomology, Lemma 59.55.3 (Tag 0959). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_0e.hex_e5.Def_FiniteFields_Etale_FiniteLocalSystems
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_31.hex_d8.Def_FiniteFields_Etale_Stratification
import Definitions.hex_b7.hex_d8.Def_WeilConjectures_Etale_ClosedComplement
import Definitions.hex_3e.hex_a6.Def_WeilConjectures_Etale_ClosedPushforward
import Definitions.hex_c7.hex_2e.Def_WeilConjectures_Etale_Coefficients
import Definitions.hex_96.hex_0c.Def_WeilConjectures_Etale_Excision
import Definitions.hex_0c.hex_a3.Def_WeilConjectures_Etale_LowerShriek
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_1f.hex_2b.Def_WeilConjectures_TraceFormula_FinitenessFiniteClosed

set_option autoImplicit false
open WeilConjectures.TraceFormula.Finiteness
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Topology
open WeilConjectures.Etale
universe u

theorem WeilConjectures.TraceFormula.Finiteness.isFiniteLocallyConstant_closedStratification {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i] [TopologicalSpace.NoetherianSpace X]
    (S : ConstructibleEtaleStratification Z) {G : SmallEtaleAbelianSheaf Z}
    (hS : ∀ k : S.ι, IsFiniteLocallyConstant ((smallEtalePullback (S.map k)).obj G))
    (o : (closedStratification i S).ι) :
    IsFiniteLocallyConstant ((smallEtalePullback ((closedStratification i S).map o)).obj
      ((smallEtalePushforward i).obj G)) := by sorry
