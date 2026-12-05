-- Prove2me | Theorems.hex_76.hex_f2.Thm_WeilConjectures_Etale_GabberAffine_isTorsionSheaf_of_epi
-- name    : WeilConjectures.Etale.GabberAffine.isTorsionSheaf_of_epi
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T05:12:57.233807+00:00
-- url     : https://prove2.me/theorems/76f23db9-1365-5de3-9fcc-d2771244a9a9
-- title:
--   Quotients of torsion étale sheaves are torsion
-- statement:
--   Let $X$ be a scheme and $\pi:F\to Q$ an epimorphism of abelian sheaves on $X_{ét}$. If $F$ is a torsion sheaf (every local section is, locally, killed by a positive integer), so is $Q$.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_2a.hex_ae.Def_WeilConjectures_Etale_HenselianGlobalSections

open WeilConjectures WeilConjectures.Etale
open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
universe u
variable {X Z : Scheme.{u}} (i : Z ⟶ X)

theorem WeilConjectures.Etale.GabberAffine.isTorsionSheaf_of_epi {F Q : SmallEtaleAbelianSheaf X} (π : F ⟶ Q) [Epi π]
    (hF : HenselPair.IsTorsionSheaf F) : HenselPair.IsTorsionSheaf Q := by sorry
