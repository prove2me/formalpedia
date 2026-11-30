-- Prove2me | Theorems.hex_6a.hex_1b.Thm_UpperTheory_Reformulated_B_CoproductGeometry_cop_geom
-- name    : UpperTheory.Reformulated.B.CoproductGeometry.cop_geom
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T02:25:27.82005+00:00
-- url     : https://prove2.me/theorems/6a1b0efc-16ba-4342-b9d3-817834ec4513
-- title:
--   Coproduct Geometry: cop geom
-- statement:
--   The Coproduct Geometry construction uses the cop geom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/CoproductGeometry.lean#L3-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/CoproductGeometry.lean#L3-L53

import Mathlib
import Definitions.hex_1d.hex_77.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CoproductGeometry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.CoproductGeometry.cop_geom :
    ∀ {R κ : Type} [inst : CommRing R] [IsNoetherianRing R]
    [inst_2 : NormedField κ] [IsUltrametricDist κ] (m : Ideal R) (y : R →+* κ),
    (∀ (x : R), ‖(y : R → κ) x‖ ≤ (1 : ℝ)) →
      (∀ x ∈ m, ‖(y : R → κ) x‖ < (1 : ℝ)) →
        ∃ a < (1 : ℝ), (0 : ℝ) ≤ a ∧ ∀ (n : ℕ), ∀ x ∈ m ^ n, ‖(y : R → κ) x‖ ≤ a ^ n := by sorry
