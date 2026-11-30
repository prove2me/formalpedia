-- Prove2me | Theorems.hex_be.hex_7d.Thm_ReciprocityTheory_ChartRestriction_G_H1_primeLogSum_log_factorial_eq
-- name    : ReciprocityTheory.ChartRestriction.G.H1.primeLogSum_log_factorial_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T23:45:15.511056+00:00
-- url     : https://prove2.me/theorems/be7d061b-a915-4578-a462-b644e11c4ec7
-- title:
--   H1: prime Log Sum log factorial eq
-- statement:
--   The H1 construction uses the prime Log Sum log factorial eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/FirstCohomology/PrimeLogSum.lean#L41-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/FirstCohomology/PrimeLogSum.lean#L41-L54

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

theorem ReciprocityTheory.ChartRestriction.G.H1.primeLogSum_log_factorial_eq (N : ℕ) :
    Real.log ((N.factorial : ℕ) : ℝ) = ∑ p ∈ (Finset.Iic N).filter Nat.Prime,
      ((N.factorial.factorization p : ℕ) : ℝ) * Real.log p := by sorry
