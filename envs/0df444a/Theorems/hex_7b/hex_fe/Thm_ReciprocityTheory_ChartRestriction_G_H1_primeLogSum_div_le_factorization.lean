-- Prove2me | Theorems.hex_7b.hex_fe.Thm_ReciprocityTheory_ChartRestriction_G_H1_primeLogSum_div_le_factorization
-- name    : ReciprocityTheory.ChartRestriction.G.H1.primeLogSum_div_le_factorization
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T23:44:57.811974+00:00
-- url     : https://prove2.me/theorems/7bfe5dfa-2e67-52f7-b70a-f82acc9d81ee
-- title:
--   H1: prime Log Sum div le factorization
-- statement:
--   The H1 construction uses the prime Log Sum div le factorization property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/FirstCohomology/PrimeLogSum.lean#L24-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/FirstCohomology/PrimeLogSum.lean#L24-L39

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

theorem ReciprocityTheory.ChartRestriction.G.H1.primeLogSum_div_le_factorization (N p : ℕ) (hp : p.Prime) (hpN : p ≤ N) :
    N / p ≤ (N.factorial).factorization p := by sorry
