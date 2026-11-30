-- Prove2me | Theorems.hex_c0.hex_cb.Thm_GlobalTheory_T_cmCharacters_of_nearestPlane_of_short_integers
-- name    : GlobalTheory.T.cmCharacters_of_nearestPlane_of_short_integers
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T16:09:03.26013+00:00
-- url     : https://prove2.me/theorems/c0cb9c78-9ba0-5a58-af70-30a1afcdd816
-- title:
--   T: cm Characters of nearest Plane of short integers
-- statement:
--   The T construction uses the cm Characters of nearest Plane of short integers property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusSplitting/CmCharactersOfNearestPlaneOfShortIntegersStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusSplitting/CmCharactersOfNearestPlaneOfShortIntegersStatement.lean#L6-L7

import Mathlib
import Definitions.hex_55.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_CmCharactersOfNearestPlaneOfShortIntegers
import Definitions.hex_d5.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_SplitSt
import Definitions.hex_37.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GaussianTailBound
import Definitions.hex_4b.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_CmCharactersOfNearestPlaneOfShortIntegersStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Complex ReciprocityTheory.ChartRestriction.G.I2

theorem GlobalTheory.T.cmCharacters_of_nearestPlane_of_short_integers : Ext.NearestPlane → (∀ (E : Type) [Field E] [NumberField E] [IsCMField E], ∃ ω : Fin (Module.finrank ℚ E) → 𝓞 E, LinearIndependent ℚ (fun j => (ω j : E)) ∧ ∀ j (τ : E →+* ℂ), ‖τ (ω j : E)‖ ≤ omStar (E := E)) → CharStatement := by sorry
