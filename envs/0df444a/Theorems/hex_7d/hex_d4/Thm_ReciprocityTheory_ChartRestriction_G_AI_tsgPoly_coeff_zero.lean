-- Prove2me | Theorems.hex_7d.hex_d4.Thm_ReciprocityTheory_ChartRestriction_G_AI_tsgPoly_coeff_zero
-- name    : ReciprocityTheory.ChartRestriction.G.AI.tsgPoly_coeff_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T09:55:41.347042+00:00
-- url     : https://prove2.me/theorems/7dd49710-27ef-4ea4-9150-a61b0599b590
-- title:
--   AI: tsg Poly coeff zero
-- statement:
--   The AI construction uses the tsg Poly coeff zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArithmeticIntersection/TsgPolyVolPolyCoeffEven.lean#L28-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArithmeticIntersection/TsgPolyVolPolyCoeffEven.lean#L28-L31

import Definitions.hex_52.hex_05.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_APrime
import Definitions.hex_35.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_TsgPolyVolPolyCoeffEven
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AI
open Polynomial

theorem ReciprocityTheory.ChartRestriction.G.AI.tsgPoly_coeff_zero (D : ℕ) (κ : ℕ → ℝ) (P : ℝ[X]) : (tsgPoly D κ P).coeff 0 = 0 := by sorry
