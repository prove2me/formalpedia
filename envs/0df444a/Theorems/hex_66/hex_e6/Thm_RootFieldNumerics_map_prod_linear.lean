-- Prove2me | Theorems.hex_66.hex_e6.Thm_RootFieldNumerics_map_prod_linear
-- name    : RootFieldNumerics.map_prod_linear
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T23:59:09.361706+00:00
-- url     : https://prove2.me/theorems/66e6d7ba-664a-49b2-85f5-cd9c09808ab4
-- title:
--   Root Field Numerics: map prod linear
-- statement:
--   The Root Field Numerics construction uses the map prod linear property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/MapProdLinear.lean#L5-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/MapProdLinear.lean#L5-L16

import Mathlib
import Definitions.hex_2c.hex_19.Def_Development_WeilBound_CoreStatements_FlagImmersions_MapProdLinear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial

theorem RootFieldNumerics.map_prod_linear (J : Type) [Fintype J] (d : ℕ) (Φ : MvPolynomial J ℝ →ₗ[ℝ] ℝ)
    (c : Fin d → J → ℝ) :
    Φ (∏ k, ∑ j, C (c k j) * X j) =
      ∑ w : Fin d → J, (∏ k, c k (w k)) * Φ (monomial (∑ k, Finsupp.single (w k) 1) 1) := by sorry
