-- Prove2me | Theorems.hex_81.hex_29.Thm_WeilConjectures_Etale_isConstructibleTorsion_shriek
-- name    : WeilConjectures.Etale.isConstructibleTorsion_shriek
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T08:59:52.643849+00:00
-- url     : https://prove2.me/theorems/81293b4a-00a6-5f43-904a-5cd236fb0a1f
-- title:
--   Extension by zero of a finite locally constant sheaf along an étale morphism is constructible
-- statement:
--   Let $j:U\to X$ be étale, separated and quasi-compact with $X$ locally noetherian (universe $u$). For every finite locally constant abelian sheaf $G$ on $U_{ét}$, $j_!G$ is a constructible torsion sheaf on $X_{ét}$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 73.1 (tag 03S8): $j_!\underline M$ is constructible for $j$ étale between quasi-compact quasi-separated schemes and $M$ finite, p. 122. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ac.hex_32.Def_FiniteFields_Etale_ConstructibleSerre
import Definitions.hex_21.hex_f1.Def_FiniteFields_Etale_ConstructibleSerreComplement
import Definitions.hex_15.hex_44.Def_FiniteFields_Etale_StratificationComplement
import Definitions.hex_0c.hex_a3.Def_WeilConjectures_Etale_LowerShriek

open WeilConjectures
open WeilConjectures.Etale
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology FiniteFields.Etale
universe u
set_option backward.isDefEq.respectTransparency.types false
variable {U X : Scheme.{u}} (j : U ⟶ X)
variable [Etale j] [IsSeparated j] [QuasiCompact j]

theorem WeilConjectures.Etale.isConstructibleTorsion_shriek [IsLocallyNoetherian X]
    {G : SmallEtaleAbelianSheaf U} (hG : IsFiniteLocallyConstant G) :
    IsConstructibleTorsion ((shriek j).obj G) := by sorry
