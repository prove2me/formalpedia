-- Prove2me | Theorems.hex_ba.hex_25.Thm_ReciprocityTheory_ChartRestriction_G_H1_primeLogSum_tele
-- name    : ReciprocityTheory.ChartRestriction.G.H1.primeLogSum_tele
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T23:45:37.733436+00:00
-- url     : https://prove2.me/theorems/ba254d67-f518-40dc-b2ac-3000196c051f
-- title:
--   H1: prime Log Sum tele
-- statement:
--   The H1 construction uses the prime Log Sum tele property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/FirstCohomology/PrimeLogSum.lean#L143-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/FirstCohomology/PrimeLogSum.lean#L143-L185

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

theorem ReciprocityTheory.ChartRestriction.G.H1.primeLogSum_tele (m : ℕ) (hm : 2 ≤ m) :
    Real.log ((m + 1 : ℕ) : ℝ) / (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1)) ≤
      (Real.log (m : ℝ) + 1) / ((m : ℝ) - 1) -
        (Real.log ((m + 1 : ℕ) : ℝ) + 1) / (((m + 1 : ℕ) : ℝ) - 1) := by sorry
