-- Prove2me | Theorems.hex_d5.hex_df.Thm_GroundTheory_Arith_SchemeCoh_smul_pushforward
-- name    : GroundTheory.Arith.SchemeCoh.smul_pushforward
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:48:40.295145+00:00
-- url     : https://prove2.me/theorems/d5dfbcbf-a98e-5fa9-9b7f-e8594d074c78
-- title:
--   Scheme Coh: smul pushforward
-- statement:
--   The Scheme Coh construction uses the smul pushforward property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProjectiveCohomology/ImmersionPush.lean#L27-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProjectiveCohomology/ImmersionPush.lean#L27-L29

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

theorem GroundTheory.Arith.SchemeCoh.smul_pushforward (F : X.Modules) {U : Y.Opens} (r : Γ(Y, U))
    (m : Γ((Scheme.Modules.pushforward i).obj F, U)) :
    r • m = (i.app U r • (show Γ(F, i ⁻¹ᵁ U) from m) : Γ(F, i ⁻¹ᵁ U)) := by sorry
