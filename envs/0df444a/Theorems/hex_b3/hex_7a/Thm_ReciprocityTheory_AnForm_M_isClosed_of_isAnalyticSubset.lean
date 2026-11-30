-- Prove2me | Theorems.hex_b3.hex_7a.Thm_ReciprocityTheory_AnForm_M_isClosed_of_isAnalyticSubset
-- name    : ReciprocityTheory.AnForm.M.isClosed_of_isAnalyticSubset
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T14:03:08.631894+00:00
-- url     : https://prove2.me/theorems/b37a70fc-e6d3-45cb-9826-3258e0581934
-- title:
--   M: is Closed of is Analytic Subset
-- statement:
--   The M construction uses the is Closed of is Analytic Subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/PotentialTheory/Degree.lean#L17-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/PotentialTheory/Degree.lean#L17-L46

import Definitions.hex_8d.hex_a6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsPotentialPullbackStatement
import Definitions.hex_41.hex_1b.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Pullback
import Definitions.hex_86.hex_5c.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_AnalyticSubsetChartLocal
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_19.hex_fa.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Partition
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_74.hex_66.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_DegreeSheets
import Definitions.hex_df.hex_79.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Degree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open MeasureTheory FinHolAtlas Filter Topology
noncomputable section
variable {e : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem ReciprocityTheory.AnForm.M.isClosed_of_isAnalyticSubset (A : FinHolAtlas e X) {S : Set X}
    (hS : A.IsAnalyticSubset S) : IsClosed S := by sorry
