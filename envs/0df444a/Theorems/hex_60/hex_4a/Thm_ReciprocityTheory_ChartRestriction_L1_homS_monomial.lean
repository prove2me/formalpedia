-- Prove2me | Theorems.hex_60.hex_4a.Thm_ReciprocityTheory_ChartRestriction_L1_homS_monomial
-- name    : ReciprocityTheory.ChartRestriction.L1.homS_monomial
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T10:59:01.036029+00:00
-- url     : https://prove2.me/theorems/604a7d42-68d7-5ee8-a974-a3706f0fa4de
-- title:
--   L1: hom S monomial
-- statement:
--   The L1 construction uses the hom S monomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/UnramifiedIntegrals/RedProjA.lean#L27-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/UnramifiedIntegrals/RedProjA.lean#L27-L36

import Mathlib
import Definitions.hex_89.hex_83.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_RedDefs
import Definitions.hex_c4.hex_1b.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_RedProjA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical
open Formalism.L2.Th1.CM Formalism.L2.Th1.F Polynomial
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.L1
variable {K : Type} [Field K] (U : PowerSeries K)

theorem ReciprocityTheory.ChartRestriction.L1.homS_monomial (m i : ℕ) (hi : i ≤ m) (a : K) :
    homS U m (monomial i a) = PowerSeries.C a * U ^ i * PowerSeries.X ^ (2 * (m - i)) := by sorry
