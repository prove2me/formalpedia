-- Prove2me | Theorems.hex_80.hex_e8.Thm_P2M_GroundTheory_Arith_SchemeCoh_formal__comm_e599044a6921
-- name    : P2M_GroundTheory_Arith_SchemeCoh_formal__comm_e599044a6921
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T13:55:21.676692+00:00
-- url     : https://prove2.me/theorems/80e8fe3d-5443-51fb-b152-37f7d67ab1a6
-- title:
--   P2 M Ground Theory Arith Scheme Coh formal  comm e599044a6921: P2 M Ground Theory Arith Scheme Coh formal  comm e599044a6921
-- statement:
--   The P2 M Ground Theory Arith Scheme Coh formal  comm e599044a6921 construction uses the P2 M Ground Theory Arith Scheme Coh formal  comm e599044a6921 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/FormalCompare.lean#L31-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/FormalCompare.lean#L31-L38

import Mathlib
import Definitions.hex_57.hex_3c.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalTower
import Definitions.hex_b8.hex_b8.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalCompare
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

theorem P2M_GroundTheory_Arith_SchemeCoh_formal__comm_e599044a6921 (n : ℕ) :
    (formalτE I F q n).comp (formalι I F q (n + 1)) = (formalι I F q n).comp (formalτP I F q n) := by sorry

alias «GroundTheory».«Arith».«SchemeCoh».«formalι_comm» := P2M_GroundTheory_Arith_SchemeCoh_formal__comm_e599044a6921
