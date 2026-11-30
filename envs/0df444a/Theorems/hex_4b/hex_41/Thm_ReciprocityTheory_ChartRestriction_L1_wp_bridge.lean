-- Prove2me | Theorems.hex_4b.hex_41.Thm_ReciprocityTheory_ChartRestriction_L1_wp_bridge
-- name    : ReciprocityTheory.ChartRestriction.L1.wp_bridge
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T09:44:10.604718+00:00
-- url     : https://prove2.me/theorems/4b4158d3-09c9-458b-8cd9-e8b64c01a034
-- title:
--   L1: wp bridge
-- statement:
--   The L1 construction uses the wp bridge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/UnramifiedIntegrals/FgAnWp.lean#L15-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/UnramifiedIntegrals/FgAnWp.lean#L15-L19

import Mathlib
import Definitions.hex_49.hex_d7.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_LatModel
import Definitions.hex_fa.hex_90.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_FgAnWp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.L1
open PowerSeries Formalism.G Formalism.LT Formalism.L2.Th1.CM
open Formalism.L2.Th1

theorem ReciprocityTheory.ChartRestriction.L1.wp_bridge (l : ℕ) [Fact l.Prime] (L : PeriodPair) (ι : ℂ ≃+* ℂ_[l]) :
    A.wpReg (A.shortW (ι L.g₂) (ι L.g₃)) = PowerSeries.map (ι : ℂ →+* ℂ_[l]) (F.pSeries L) := by sorry
