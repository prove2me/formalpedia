-- Prove2me | Theorems.hex_98.hex_97.Thm_GroundTheory_Arith_SchemeCoh_finite_H_of_isProper
-- name    : GroundTheory.Arith.SchemeCoh.finite_H_of_isProper
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T15:20:12.720516+00:00
-- url     : https://prove2.me/theorems/98974c0a-6427-5727-8ea5-3c00da69a77c
-- title:
--   Scheme Coh: finite H of is Proper
-- statement:
--   The Scheme Coh construction uses the finite H of is Proper property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperFiniteness.lean#L23-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperFiniteness.lean#L23-L26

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

theorem GroundTheory.Arith.SchemeCoh.finite_H_of_isProper {X : Scheme.{u}} [X.Over (Spec (.of A))]
    [IsProper (X ↘ Spec (.of A))] (F : X.Modules) (hF : IsCoherent F) (p : ℕ) :
    Module.Finite A (Sheaf.H.{u} (modulesAb F) p) := by sorry
