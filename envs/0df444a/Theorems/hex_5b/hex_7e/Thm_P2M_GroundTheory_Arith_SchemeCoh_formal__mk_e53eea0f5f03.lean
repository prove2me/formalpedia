-- Prove2me | Theorems.hex_5b.hex_7e.Thm_P2M_GroundTheory_Arith_SchemeCoh_formal__mk_e53eea0f5f03
-- name    : P2M_GroundTheory_Arith_SchemeCoh_formal__mk_e53eea0f5f03
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:57:11.839167+00:00
-- url     : https://prove2.me/theorems/5b7ea3d1-4836-57b3-a9d3-e0f8eebed993
-- title:
--   P2 M Ground Theory Arith Scheme Coh formal  mk e53eea0f5f03: P2 M Ground Theory Arith Scheme Coh formal  mk e53eea0f5f03
-- statement:
--   The P2 M Ground Theory Arith Scheme Coh formal  mk e53eea0f5f03 construction uses the P2 M Ground Theory Arith Scheme Coh formal  mk e53eea0f5f03 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/FormalTower.lean#L66-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/FormalTower.lean#L66-L67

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

theorem P2M_GroundTheory_Arith_SchemeCoh_formal__mk_e53eea0f5f03 (n : ℕ) (h : Sheaf.H.{u} (modulesAb F) q) :
    formalι I F q n (Submodule.Quotient.mk h) = formalβ I F q n h := by sorry

alias «GroundTheory».«Arith».«SchemeCoh».«formalι_mk» := P2M_GroundTheory_Arith_SchemeCoh_formal__mk_e53eea0f5f03
