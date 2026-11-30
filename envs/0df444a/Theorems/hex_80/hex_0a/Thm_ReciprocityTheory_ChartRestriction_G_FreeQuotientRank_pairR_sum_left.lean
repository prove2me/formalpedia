-- Prove2me | Theorems.hex_80.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_FreeQuotientRank_pairR_sum_left
-- name    : ReciprocityTheory.ChartRestriction.G.FreeQuotientRank.pairR_sum_left
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-25T10:22:28.412412+00:00
-- url     : https://prove2.me/theorems/800a5bbf-cc10-510e-ae2a-150d5736e76e
-- title:
--   Free Quotient Rank: pair R sum left
-- statement:
--   The Free Quotient Rank construction uses the pair R sum left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/Rationality/BetaPf.lean#L13-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/Rationality/BetaPf.lean#L13-L17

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

theorem ReciprocityTheory.ChartRestriction.G.FreeQuotientRank.pairR_sum_left {f : ℕ} {ι : Type*} (s : Finset ι) (v : Fin f → ℝ) (g : ι → ℝ)
    (w : ι → Fin f → ℝ) : pairR (∑ j ∈ s, g j • w j) v = ∑ j ∈ s, g j * pairR (w j) v := by sorry
