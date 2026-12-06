-- Prove2me | Theorems.hex_54.hex_2f.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_serre_all
-- name    : GroundTheory.Arith.SchemeCoh.ProjSpace.serre_all
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:48:24.042315+00:00
-- url     : https://prove2.me/theorems/542f26d7-54a5-5221-bc34-a288c99fa3f2
-- title:
--   Proj Space: serre all
-- statement:
--   The Proj Space construction uses the serre all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProjectiveCohomology/SerreP.lean#L78-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProjectiveCohomology/SerreP.lean#L78-L93

import Mathlib
import Definitions.hex_42.hex_28.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_GlobalGen
import Definitions.hex_8d.hex_b6.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_PSpaceFinite
import Definitions.hex_06.hex_c4.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_ModulesAbExact
import Definitions.hex_8c.hex_1a.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_SheafH
import Definitions.hex_9b.hex_13.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_SerrePAux
import Definitions.hex_3f.hex_43.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_SerreP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits MonoidalCategory
  MvPolynomial
universe w' u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
open GroundTheory.Arith.SchemeCoh.ProjSpace
variable {A : Type u} [CommRing A] [IsNoetherianRing A] {n : ℕ}
  [HasExt.{w'} (Sheaf (Opens.grothendieckTopology (projectiveSpace A n).toTopCat) AddCommGrpCat.{u})]
attribute [local instance] algebraOfOver

theorem GroundTheory.Arith.SchemeCoh.ProjSpace.serre_all (d : ℕ) : ∀ p : ℕ, n < p + d →
    ∀ G : (projectiveSpace A n).Modules, IsCoherent G →
      Module.Finite A (Sheaf.H.{w'} (modulesAb G) p) ∧
      (0 < p → ∃ q₀ : ℕ, ∀ q : ℕ, q₀ ≤ q →
        Subsingleton (Sheaf.H.{w'} (modulesAb (twist G q)) p)) := by sorry
