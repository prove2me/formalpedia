-- Prove2me | Theorems.hex_c0.hex_7f.Thm_ReciprocityTheory_ChartRestriction_DS_sum_split_diag_low
-- name    : ReciprocityTheory.ChartRestriction.DS.sum_split_diag_low
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:10:27.925935+00:00
-- url     : https://prove2.me/theorems/c07f764f-12f6-5b9e-9fc1-083ab78b3f79
-- title:
--   DS: sum split diag low
-- statement:
--   The DS construction uses the sum split diag low property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/OmegaA.lean#L182-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/OmegaA.lean#L182-L207

import Definitions.hex_fa.hex_b3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_TriDens
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_bb.hex_dc.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_OmegaA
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

theorem ReciprocityTheory.ChartRestriction.DS.sum_split_diag_low (f : Fin N → Fin N → ℝ) :
    ∑ p : Fin N × Fin N, f p.1 p.2 = ∑ a, f a a + ∑ l : LoOm N, (f l.1.1 l.1.2 + f l.1.2 l.1.1) := by sorry
