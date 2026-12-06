-- Prove2me | Theorems.hex_b2.hex_25.Thm_GroundTheory_Arith_SchemeCoh_finiteH_of_isProper
-- name    : GroundTheory.Arith.SchemeCoh.finiteH_of_isProper
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T15:26:09.051395+00:00
-- url     : https://prove2.me/theorems/b2257383-3010-5a59-b39a-4e3ace091b63
-- title:
--   Scheme Coh: finite H of is Proper
-- statement:
--   The Scheme Coh construction uses the finite H of is Proper property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperFiniteness.lean#L17-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperFiniteness.lean#L17-L21

import Mathlib
import Definitions.hex_67.hex_61.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FinitenessStep
import Definitions.hex_d0.hex_8e.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperFiniteness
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
open AlgebraicGeometry CategoryTheory TopologicalSpace
universe u
noncomputable section
attribute [local instance] algebraOfOver
variable {A : Type u} [CommRing A] [IsNoetherianRing A]

theorem GroundTheory.Arith.SchemeCoh.finiteH_of_isProper {X : Scheme.{u}} [X.Over (Spec (.of A))]
    [IsProper (X ↘ Spec (.of A))] (F : X.Modules) (hF : IsCoherent F) : FiniteH.{u} A F := by sorry
