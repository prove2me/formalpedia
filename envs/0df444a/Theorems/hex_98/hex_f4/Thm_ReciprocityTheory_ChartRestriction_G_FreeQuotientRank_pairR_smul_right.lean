-- Prove2me | Theorems.hex_98.hex_f4.Thm_ReciprocityTheory_ChartRestriction_G_FreeQuotientRank_pairR_smul_right
-- name    : ReciprocityTheory.ChartRestriction.G.FreeQuotientRank.pairR_smul_right
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T07:58:52.722651+00:00
-- url     : https://prove2.me/theorems/98f47b29-216f-434b-9a5f-a267f0d2506b
-- title:
--   Free Quotient Rank: pair R smul right
-- statement:
--   The Free Quotient Rank construction uses the pair R smul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/Rationality/BetaPf.lean#L26-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/Rationality/BetaPf.lean#L26-L28

import Definitions.hex_26.hex_64.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_Rationality_BetaSt
import Definitions.hex_e4.hex_0d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_Rationality_BetaPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FreeQuotientRank
open Finset

theorem ReciprocityTheory.ChartRestriction.G.FreeQuotientRank.pairR_smul_right {f : ℕ} (a : ℝ) (u v : Fin f → ℝ) : pairR u (a • v) = a * pairR u v := by sorry
