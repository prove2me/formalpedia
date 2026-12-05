-- Prove2me | Theorems.hex_d3.hex_95.Thm_WeilConjectures_TraceFormula_Proj_bijective_res_bcMap_of_isAlgebraic
-- name    : WeilConjectures.TraceFormula.Proj.bijective_res_bcMap_of_isAlgebraic
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T18:00:40.816312+00:00
-- url     : https://prove2.me/theorems/d3950da1-d853-5f5c-9a0c-3ab504b16305
-- title:
--   Cohomology of the projective line is invariant under algebraic extension
-- statement:
--   For an algebraic extension $\kappa\subset\kappa'$ with $\kappa$ separably closed, restriction from $\mathbb P^1_\kappa$ to $\mathbb P^1_{\kappa'}$ is bijective on $H^q$ of every abelian étale sheaf.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_81.hex_19.Def_WeilConjectures_Etale_GabberRestriction
import Definitions.hex_7f.hex_82.Def_WeilConjectures_ProjectiveLine

open WeilConjectures
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] ULift.algebra'

theorem WeilConjectures.TraceFormula.Proj.bijective_res_bcMap_of_isAlgebraic (κ κ' : Type) [Field κ] [Field κ'] [IsSepClosed κ]
    [Algebra κ κ'] [Algebra.IsAlgebraic κ κ'] (F : SmallEtaleAbelianSheaf (P1 κ)) (q : ℕ) :
    Function.Bijective (GabberAffine.res (P1.bcMap κ κ') F q) := by sorry
