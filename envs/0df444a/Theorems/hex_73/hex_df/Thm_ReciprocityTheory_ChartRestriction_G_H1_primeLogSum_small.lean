-- Prove2me | Theorems.hex_73.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_H1_primeLogSum_small
-- name    : ReciprocityTheory.ChartRestriction.G.H1.primeLogSum_small
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T23:45:05.269191+00:00
-- url     : https://prove2.me/theorems/73df408c-e81b-587d-ae26-4fa4ca302232
-- title:
--   H1: prime Log Sum small
-- statement:
--   The H1 construction uses the prime Log Sum small property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/FirstCohomology/PrimeLogSum.lean#L229-L268
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/FirstCohomology/PrimeLogSum.lean#L229-L268

import Definitions.hex_13.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_ReducedBasisStatement
import Definitions.hex_25.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_PrimeLogSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.H1

theorem ReciprocityTheory.ChartRestriction.G.H1.primeLogSum_small :
    ∑ p ∈ (Finset.Iic 30).filter Nat.Prime, Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) ≤
      Real.log 2 * (1 / 2 + 2 / 6 + 3 / 20 + 3 / 42 + 4 / 110 + 4 / 156 + 5 / 272 + 5 / 342 +
        5 / 506 + 5 / 812) := by sorry
