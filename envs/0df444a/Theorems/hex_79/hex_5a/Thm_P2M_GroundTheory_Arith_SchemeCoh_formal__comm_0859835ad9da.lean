-- Prove2me | Theorems.hex_79.hex_5a.Thm_P2M_GroundTheory_Arith_SchemeCoh_formal__comm_0859835ad9da
-- name    : P2M_GroundTheory_Arith_SchemeCoh_formal__comm_0859835ad9da
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T13:53:54.639223+00:00
-- url     : https://prove2.me/theorems/795a07c1-9c67-5889-960f-c5b8ae620e20
-- title:
--   P2 M Ground Theory Arith Scheme Coh formal  comm 0859835ad9da: P2 M Ground Theory Arith Scheme Coh formal  comm 0859835ad9da
-- statement:
--   The P2 M Ground Theory Arith Scheme Coh formal  comm 0859835ad9da construction uses the P2 M Ground Theory Arith Scheme Coh formal  comm 0859835ad9da property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/FormalCompare.lean#L40-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/FormalCompare.lean#L40-L43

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

theorem P2M_GroundTheory_Arith_SchemeCoh_formal__comm_0859835ad9da (n : ℕ) :
    (formalτQ I F q n).comp (formalπ I F q (n + 1)) = (formalπ I F q n).comp (formalτE I F q n) := by sorry

alias «GroundTheory».«Arith».«SchemeCoh».«formalπ_comm» := P2M_GroundTheory_Arith_SchemeCoh_formal__comm_0859835ad9da
