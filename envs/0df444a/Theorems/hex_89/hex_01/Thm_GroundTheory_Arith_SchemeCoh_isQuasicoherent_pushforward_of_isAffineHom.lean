-- Prove2me | Theorems.hex_89.hex_01.Thm_GroundTheory_Arith_SchemeCoh_isQuasicoherent_pushforward_of_isAffineHom
-- name    : GroundTheory.Arith.SchemeCoh.isQuasicoherent_pushforward_of_isAffineHom
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T08:32:51.490817+00:00
-- url     : https://prove2.me/theorems/8901117c-d056-4e30-890b-a59692148ffe
-- title:
--   Scheme Coh: is Quasicoherent pushforward of is Affine Hom
-- statement:
--   The Scheme Coh construction uses the is Quasicoherent pushforward of is Affine Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProjectiveCohomology/ImmersionPush.lean#L31-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProjectiveCohomology/ImmersionPush.lean#L31-L58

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

theorem GroundTheory.Arith.SchemeCoh.isQuasicoherent_pushforward_of_isAffineHom [IsAffineHom i] (F : X.Modules)
    [F.IsQuasicoherent] : ((Scheme.Modules.pushforward i).obj F).IsQuasicoherent := by sorry
