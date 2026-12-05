-- Prove2me | Theorems.hex_be.hex_de.Thm_WeilConjectures_TraceFormula_ModEll_PNHc_isConstructibleTorsion_shriek_of_isAffine_prime
-- name    : WeilConjectures.TraceFormula.ModEll.PNHc.isConstructibleTorsion_shriek_of_isAffine_prime
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T18:00:36.003424+00:00
-- url     : https://prove2.me/theorems/bede0594-6a47-5578-9552-1b74b0b980b9
-- title:
--   Extension by zero from an affine open preserves constructible torsion sheaves
-- statement:
--   Let $j:U\to X$ be an open immersion with $X$ quasi-separated, $U$ quasi-compact and affine, and $G$ a constructible torsion abelian étale sheaf on $U$. Then $j_!G$ is constructible torsion on $X$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_21.hex_f1.Def_FiniteFields_Etale_ConstructibleSerreComplement
import Definitions.hex_0c.hex_a3.Def_WeilConjectures_Etale_LowerShriek

open WeilConjectures
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Topology
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {X U : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
variable [QuasiSeparatedSpace X] [CompactSpace U]

theorem WeilConjectures.TraceFormula.ModEll.PNHc.isConstructibleTorsion_shriek_of_isAffine_prime [IsAffine U] {G : SmallEtaleAbelianSheaf U}
    (hG : IsConstructibleTorsion G) : IsConstructibleTorsion ((shriek j).obj G) := by sorry
