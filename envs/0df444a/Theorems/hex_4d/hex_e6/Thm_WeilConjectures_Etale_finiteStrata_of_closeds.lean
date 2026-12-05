-- Prove2me | Theorems.hex_4d.hex_e6.Thm_WeilConjectures_Etale_finiteStrata_of_closeds
-- name    : WeilConjectures.Etale.finiteStrata_of_closeds
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T07:29:19.425512+00:00
-- url     : https://prove2.me/theorems/4de6ae8b-3890-589f-93b8-1b5000c34876
-- title:
--   Every closed subset admits finite strata for an étale separated quasi-compact morphism
-- statement:
--   Let $j:U\to X$ be étale, separated and quasi-compact with $X$ noetherian (universe $u$). Every closed subset $Z$ of $X$ is a finite disjoint union of images of immersions $t_i:T_i\to X$ with $U\times_XT_i\to T_i$ finite (`FiniteStrata j Z`).
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 72.1 (tag 03S0): partition of $X$ over whose parts an étale $U\to X$ becomes finite, p. 120. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_23.hex_1b.Def_WeilConjectures_Etale_FiniteStrataStratification

open WeilConjectures
open WeilConjectures.Etale
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology FiniteFields.Etale
universe u
set_option backward.isDefEq.respectTransparency.types false
variable {U X : Scheme.{u}} (j : U ⟶ X)
variable [Etale j] [IsSeparated j] [QuasiCompact j]

theorem WeilConjectures.Etale.finiteStrata_of_closeds [IsNoetherian X] (Z : TopologicalSpace.Closeds X) :
    FiniteStrata j (Z : Set X) := by sorry
