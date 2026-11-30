-- Prove2me | Theorems.hex_a9.hex_10.Thm_ReciprocityTheory_ChartRestriction_DS_PositiveTriangularSet_continuous_rmul
-- name    : ReciprocityTheory.ChartRestriction.DS.PositiveTriangularSet.continuous_rmul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:56:02.068368+00:00
-- url     : https://prove2.me/theorems/a910f15b-86db-5bfd-8225-29404d06b232
-- title:
--   Positive Triangular Set: continuous rmul
-- statement:
--   The Positive Triangular Set construction uses the continuous rmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/TriUniq.lean#L160-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/TriUniq.lean#L160-L161

import Definitions.hex_a8.hex_40.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_TriHaar
import Definitions.hex_92.hex_7c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_TriUniq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {N : ℕ}
open ReciprocityTheory.ChartRestriction.DS.PositiveTriangularSet

theorem ReciprocityTheory.ChartRestriction.DS.PositiveTriangularSet.continuous_rmul (g : TriCo N) : Continuous fun t : TriCo N => triCoOf (upMat t * upMat g) := by sorry
