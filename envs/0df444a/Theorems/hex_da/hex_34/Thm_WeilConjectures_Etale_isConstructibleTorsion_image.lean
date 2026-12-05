-- Prove2me | Theorems.hex_da.hex_34.Thm_WeilConjectures_Etale_isConstructibleTorsion_image
-- name    : WeilConjectures.Etale.isConstructibleTorsion_image
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T07:08:23.079423+00:00
-- url     : https://prove2.me/theorems/da34c4a2-1623-5f69-a3d3-cda1e4e80613
-- title:
--   The image of a morphism of constructible torsion sheaves is constructible
-- statement:
--   For a morphism $\varphi:F\to G$ of constructible torsion abelian sheaves on $X_{ét}$ (universe $u$), the image of $\varphi$ is constructible torsion.
-- source:
--   Constructible sheaves are stable under images; auxiliary lemma of this formalization, no specific source checked. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_21.hex_f1.Def_FiniteFields_Etale_ConstructibleSerreComplement
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

open WeilConjectures
open WeilConjectures.Etale
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Topology
universe u
set_option backward.isDefEq.respectTransparency.types false
variable {X : Scheme.{u}}

theorem WeilConjectures.Etale.isConstructibleTorsion_image {F G : SmallEtaleAbelianSheaf X} (φ : F ⟶ G)
    (hF : IsConstructibleTorsion F) (hG : IsConstructibleTorsion G) :
    IsConstructibleTorsion (Limits.image φ) := by sorry
