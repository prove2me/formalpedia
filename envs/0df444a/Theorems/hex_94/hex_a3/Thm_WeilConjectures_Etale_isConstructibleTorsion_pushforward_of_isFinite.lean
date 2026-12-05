-- Prove2me | Theorems.hex_94.hex_a3.Thm_WeilConjectures_Etale_isConstructibleTorsion_pushforward_of_isFinite
-- name    : WeilConjectures.Etale.isConstructibleTorsion_pushforward_of_isFinite
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T18:00:00.603612+00:00
-- url     : https://prove2.me/theorems/94a31c46-673f-5f30-a77b-f10ab97750cf
-- title:
--   Finite direct images preserve constructibility
-- statement:
--   Let $X$ be locally noetherian and $\pi:Y\to X$ finite. If $G$ is a constructible torsion sheaf on $Y$, then $\pi_*G$ is a constructible torsion sheaf on $X$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 73.9 (tag 095R), p. 125. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_21.hex_f1.Def_FiniteFields_Etale_ConstructibleSerreComplement

set_option autoImplicit false
open CategoryTheory AlgebraicGeometry FiniteFields.Etale

theorem WeilConjectures.Etale.isConstructibleTorsion_pushforward_of_isFinite
    {X Y : Scheme.{0}} [IsLocallyNoetherian X] (π : Y ⟶ X) [IsFinite π]
    {G : SmallEtaleAbelianSheaf Y} (hG : IsConstructibleTorsion G) :
    IsConstructibleTorsion ((smallEtalePushforward π).obj G) := by sorry
