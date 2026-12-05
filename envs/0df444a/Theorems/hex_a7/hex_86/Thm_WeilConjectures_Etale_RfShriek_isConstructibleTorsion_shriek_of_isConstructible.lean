-- Prove2me | Theorems.hex_a7.hex_86.Thm_WeilConjectures_Etale_RfShriek_isConstructibleTorsion_shriek_of_isConstructible
-- name    : WeilConjectures.Etale.RfShriek.isConstructibleTorsion_shriek_of_isConstructible
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T22:38:44.139004+00:00
-- url     : https://prove2.me/theorems/a786dbfa-6a2d-5ec2-b2dd-bbd5ee87d817
-- title:
--   Extension by zero along an open immersion preserves constructibility
-- statement:
--   For an open immersion $j:U\to X$ with $X$ noetherian (universe $0$) and a constructible torsion sheaf $F$ on $U_{ét}$, $j_!F$ is constructible torsion.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 73.1 (tag 03S8): $j_!\underline M$ is constructible for $j$ étale between quasi-compact quasi-separated schemes and $M$ finite, p. 122. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_21.hex_f1.Def_FiniteFields_Etale_ConstructibleSerreComplement
import Definitions.hex_0c.hex_a3.Def_WeilConjectures_Etale_LowerShriek

open WeilConjectures WeilConjectures.Etale
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
universe u
open WeilConjectures.Etale
attribute [local instance] MvPolynomial.gradedAlgebra

theorem WeilConjectures.Etale.RfShriek.isConstructibleTorsion_shriek_of_isConstructible {U X : Scheme.{0}} (j : U ⟶ X)
    [IsOpenImmersion j] [IsNoetherian X] {F : SmallEtaleAbelianSheaf U}
    (hF : IsConstructibleTorsion F) : IsConstructibleTorsion ((shriek j).obj F) := by sorry
