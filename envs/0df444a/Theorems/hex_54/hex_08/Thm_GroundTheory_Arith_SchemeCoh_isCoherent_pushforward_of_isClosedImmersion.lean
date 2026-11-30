-- Prove2me | Theorems.hex_54.hex_08.Thm_GroundTheory_Arith_SchemeCoh_isCoherent_pushforward_of_isClosedImmersion
-- name    : GroundTheory.Arith.SchemeCoh.isCoherent_pushforward_of_isClosedImmersion
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T08:31:20.214941+00:00
-- url     : https://prove2.me/theorems/54086fd7-a074-4a1d-8c6d-2b94adefd0e7
-- title:
--   Scheme Coh: is Coherent pushforward of is Closed Immersion
-- statement:
--   The Scheme Coh construction uses the is Coherent pushforward of is Closed Immersion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProjectiveCohomology/ImmersionPush.lean#L60-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProjectiveCohomology/ImmersionPush.lean#L60-L85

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

theorem GroundTheory.Arith.SchemeCoh.isCoherent_pushforward_of_isClosedImmersion [IsClosedImmersion i] {F : X.Modules}
    (hF : IsCoherent F) : IsCoherent ((Scheme.Modules.pushforward i).obj F) := by sorry
