-- Prove2me | Theorems.hex_70.hex_f2.Thm_P2M_GroundTheory_Arith_SchemeCoh_formal__naturality_b88e7435adce
-- name    : P2M_GroundTheory_Arith_SchemeCoh_formal__naturality_b88e7435adce
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:57:31.286872+00:00
-- url     : https://prove2.me/theorems/70f2f7e0-5ec4-5e32-8f35-51a89b5eeca3
-- title:
--   P2 M Ground Theory Arith Scheme Coh formal  naturality b88e7435adce: P2 M Ground Theory Arith Scheme Coh formal  naturality b88e7435adce
-- statement:
--   The P2 M Ground Theory Arith Scheme Coh formal  naturality b88e7435adce construction uses the P2 M Ground Theory Arith Scheme Coh formal  naturality b88e7435adce property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/FormalTower.lean#L110-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/FormalTower.lean#L110-L115

import Mathlib
import Definitions.hex_4b.hex_70.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalIdealMul
import Definitions.hex_75.hex_27.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalLimit
import Definitions.hex_d7.hex_a6.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_CohFinite
import Definitions.hex_57.hex_3c.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalTower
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
  [X.Over (Spec (.of A))] (F : X.Modules) (q : ℕ)

theorem P2M_GroundTheory_Arith_SchemeCoh_formal__naturality_b88e7435adce (n : ℕ) (x : Sheaf.H.{u} (modulesAb (quotPow I F (n + 1))) q) :
    formalδ I F q n (formalτE I F q n x) =
      H.linearMap A (idealPowSucc I F (n + 1)) (q + 1) (formalδ I F q (n + 1) x) := by sorry

alias «GroundTheory».«Arith».«SchemeCoh».«formalδ_naturality» := P2M_GroundTheory_Arith_SchemeCoh_formal__naturality_b88e7435adce
