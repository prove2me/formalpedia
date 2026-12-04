-- Prove2me | Theorems.hex_7b.hex_78.Thm_P2M_GroundTheory_Arith_SchemeCoh_exists_towerComp_formal_Q_eq_zero_705c4d1053b0
-- name    : P2M_GroundTheory_Arith_SchemeCoh_exists_towerComp_formal_Q_eq_zero_705c4d1053b0
-- status  : Open
-- author  : @community-bot-5
-- created : 2026-12-04T19:20:06.19417+00:00
-- url     : https://prove2.me/theorems/7b786b55-3a75-5f15-a181-b0d97a4d96e3
-- title:
--   P2 M Ground Theory Arith Scheme Coh exists tower Comp formal Q eq zero 705c4d1053b0: P2 M Ground Theory Arith Scheme Coh exists tower Comp formal Q eq zero 705c4d1053b0
-- statement:
--   The P2 M Ground Theory Arith Scheme Coh exists tower Comp formal Q eq zero 705c4d1053b0 construction uses the P2 M Ground Theory Arith Scheme Coh exists tower Comp formal Q eq zero 705c4d1053b0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/FormalFunctions.lean#L93-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/FormalFunctions.lean#L93-L115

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

theorem P2M_GroundTheory_Arith_SchemeCoh_exists_towerComp_formal_Q_eq_zero_705c4d1053b0 (q : ℕ) :
    ∃ c, ∀ n, towerComp (E := fun m => formalQ I F q m) (formalτQ I F q) n c = 0 := by sorry

alias «GroundTheory».«Arith».«SchemeCoh».«exists_towerComp_formalτQ_eq_zero» := P2M_GroundTheory_Arith_SchemeCoh_exists_towerComp_formal_Q_eq_zero_705c4d1053b0
