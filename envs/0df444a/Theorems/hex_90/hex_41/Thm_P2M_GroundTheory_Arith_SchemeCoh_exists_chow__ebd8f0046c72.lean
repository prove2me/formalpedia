-- Prove2me | Theorems.hex_90.hex_41.Thm_P2M_GroundTheory_Arith_SchemeCoh_exists_chow__ebd8f0046c72
-- name    : P2M_GroundTheory_Arith_SchemeCoh_exists_chow__ebd8f0046c72
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T15:07:57.146405+00:00
-- url     : https://prove2.me/theorems/90412606-bb5e-507f-910f-57aabe8c13f4
-- title:
--   P2 M Ground Theory Arith Scheme Coh exists chow  ebd8f0046c72: P2 M Ground Theory Arith Scheme Coh exists chow  ebd8f0046c72
-- statement:
--   The P2 M Ground Theory Arith Scheme Coh exists chow  ebd8f0046c72 construction uses the P2 M Ground Theory Arith Scheme Coh exists chow  ebd8f0046c72 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/ExistsChow.lean#L14-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/ExistsChow.lean#L14-L22

import Mathlib
import Definitions.hex_38.hex_68.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ChowMulti
import Definitions.hex_be.hex_a7.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ChowSegre
import Definitions.hex_55.hex_4c.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ExistsChow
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
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
universe u
noncomputable section

theorem P2M_GroundTheory_Arith_SchemeCoh_exists_chow__ebd8f0046c72 {A : Type u} [CommRing A] [IsNoetherianRing A] (X : Scheme.{u})
    [X.Over (Spec (.of A))] [IsProper (X ↘ Spec (.of A))] [IrreducibleSpace X] :
    ∃ (N : ℕ) (X' : Scheme.{u}) (i : X' ⟶ projectiveSpace A N) (π : X' ⟶ X) (U : X.Opens),
      IsClosedImmersion i ∧ i ≫ ProjSpace.toSpecBase A N = π ≫ (X ↘ Spec (.of A)) ∧
      genericPoint X ∈ U ∧ IsIso (π ∣_ U) := by sorry

alias «GroundTheory».«Arith».«SchemeCoh».«exists_chow'» := P2M_GroundTheory_Arith_SchemeCoh_exists_chow__ebd8f0046c72
