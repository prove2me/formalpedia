-- Prove2me | Theorems.hex_62.hex_4f.Thm_GroundTheory_Arith_SchemeCoh_formalFunctions_mem_range
-- name    : GroundTheory.Arith.SchemeCoh.formalFunctions_mem_range
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T19:21:20.618484+00:00
-- url     : https://prove2.me/theorems/624f4eb0-acbc-51b5-9be0-a841f61ed125
-- title:
--   Scheme Coh: formal Functions mem range
-- statement:
--   The Scheme Coh construction uses the formal Functions mem range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/FormalFunctions.lean#L119-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/FormalFunctions.lean#L119-L123

import Mathlib
import Definitions.hex_12.hex_fb.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalVanish
import Definitions.hex_b8.hex_b8.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalCompare
import Definitions.hex_9c.hex_b9.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_HasExtInstances
import Definitions.hex_6a.hex_3c.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalFunctions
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
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits
universe u
noncomputable section
attribute [local instance] algebraOfOver
variable {A : Type u} [CommRing A] [IsNoetherianRing A] (I : Ideal A) {X : Scheme.{u}}
  [X.Over (Spec (.of A))] {F : X.Modules}
variable [IsProper (X ↘ Spec (.of A))] (hF : IsCoherent F)
include hF

theorem GroundTheory.Arith.SchemeCoh.formalFunctions_mem_range (q : ℕ) {x : ∀ n, Sheaf.H.{u} (modulesAb (quotPow I F n)) q}
    (hx : x ∈ towerLimit (E := fun m => Sheaf.H.{u} (modulesAb (quotPow I F m)) q)
      (formalτE I F q)) (n : ℕ) : x n ∈ LinearMap.range (formalβ I F q n) := by sorry
