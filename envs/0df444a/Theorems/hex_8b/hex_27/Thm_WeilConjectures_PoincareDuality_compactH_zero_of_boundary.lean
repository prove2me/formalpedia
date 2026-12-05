-- Prove2me | Theorems.hex_8b.hex_27.Thm_WeilConjectures_PoincareDuality_compactH_zero_of_boundary
-- name    : WeilConjectures.PoincareDuality.compactH_zero_of_boundary
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T15:53:22.481465+00:00
-- url     : https://prove2.me/theorems/8b272f6b-9432-5a59-8dfd-edd3e78287f0
-- title:
--   Compactly supported H⁰ vanishes when the boundary is nonempty
-- statement:
--   For $X$ connected and $Z$ nonempty, $H^0(X,j_!A)=0$ for every constant sheaf $A$ on $U$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_96.hex_0c.Def_WeilConjectures_Etale_Excision
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback

open WeilConjectures
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency.types false
variable {X Z : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i]

theorem WeilConjectures.PoincareDuality.compactH_zero_of_boundary [PreconnectedSpace X] [Nonempty Z] (A : Ab.{1}) :
    Subsingleton (SmallEtaleCohomology X
      ((shriek (jCompl i)).obj (const (openCompl i).toScheme A)) 0) := by sorry
