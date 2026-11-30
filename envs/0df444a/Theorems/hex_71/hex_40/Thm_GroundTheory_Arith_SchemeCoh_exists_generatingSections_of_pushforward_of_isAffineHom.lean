-- Prove2me | Theorems.hex_71.hex_40.Thm_GroundTheory_Arith_SchemeCoh_exists_generatingSections_of_pushforward_of_isAffineHom
-- name    : GroundTheory.Arith.SchemeCoh.exists_generatingSections_of_pushforward_of_isAffineHom
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T08:41:53.373073+00:00
-- url     : https://prove2.me/theorems/71400151-d1c9-4ee2-b2df-909784448742
-- title:
--   Scheme Coh: exists generating Sections of pushforward of is Affine Hom
-- statement:
--   The Scheme Coh construction uses the exists generating Sections of pushforward of is Affine Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProjectiveCohomology/ImmersionPush.lean#L197-L226
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProjectiveCohomology/ImmersionPush.lean#L197-L226

import Mathlib
import Definitions.hex_5d.hex_a7.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_Generation
import Definitions.hex_b6.hex_79.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_ImmersionPush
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
universe u
noncomputable section
variable {X Y : Scheme.{u}}
variable (i : X ⟶ Y)
attribute [local instance] Abelian.hasFiniteBiproducts
variable {Y : Scheme.{u}}

theorem GroundTheory.Arith.SchemeCoh.exists_generatingSections_of_pushforward_of_isAffineHom {X : Scheme.{u}} (i : X ⟶ Y)
    [IsAffineHom i] (M : X.Modules) [M.IsQuasicoherent]
    (h : ∃ σ : ((Scheme.Modules.pushforward i).obj M).GeneratingSections, σ.IsFiniteType) :
    ∃ σ : M.GeneratingSections, σ.IsFiniteType := by sorry
