-- Prove2me | Theorems.hex_c4.hex_70.Thm_P2M_GroundTheory_Arith_SchemeCoh_range_formal__9ed3b71cbf2c
-- name    : P2M_GroundTheory_Arith_SchemeCoh_range_formal__9ed3b71cbf2c
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:57:30.931629+00:00
-- url     : https://prove2.me/theorems/c470847a-1cbc-5212-927a-99d930064cab
-- title:
--   P2 M Ground Theory Arith Scheme Coh range formal  9ed3b71cbf2c: P2 M Ground Theory Arith Scheme Coh range formal  9ed3b71cbf2c
-- statement:
--   The P2 M Ground Theory Arith Scheme Coh range formal  9ed3b71cbf2c construction uses the P2 M Ground Theory Arith Scheme Coh range formal  9ed3b71cbf2c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/FormalTower.lean#L75-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/FormalTower.lean#L75-L86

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

theorem P2M_GroundTheory_Arith_SchemeCoh_range_formal__9ed3b71cbf2c (n : ℕ) :
    LinearMap.range (formalι I F q n) = LinearMap.ker (formalπ I F q n) := by sorry

alias «GroundTheory».«Arith».«SchemeCoh».«range_formalι» := P2M_GroundTheory_Arith_SchemeCoh_range_formal__9ed3b71cbf2c
