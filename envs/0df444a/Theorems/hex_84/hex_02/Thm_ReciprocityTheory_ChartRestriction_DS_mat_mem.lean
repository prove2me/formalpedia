-- Prove2me | Theorems.hex_84.hex_02.Thm_ReciprocityTheory_ChartRestriction_DS_mat_mem
-- name    : ReciprocityTheory.ChartRestriction.DS.mat_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T15:02:44.518549+00:00
-- url     : https://prove2.me/theorems/8402906c-4678-581b-9e3c-fa6313f1e7fa
-- title:
--   DS: mat mem
-- statement:
--   The DS construction uses the mat mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/MeasurableEmbeddingUpqMat.lean#L187-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/MeasurableEmbeddingUpqMat.lean#L187-L189

import Definitions.hex_c6.hex_bc.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_OmegaPQ
import Definitions.hex_61.hex_f2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_MeasurableEmbeddingUpqMat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory Topology Filter
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ} {P Q : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.mat_mem (g : Formalism.BasicNotions.UpqT P Q) :
    (Formalism.BasicNotions.UpqT.mat g)ᴴ * Formalism.UG.Jpq P Q * Formalism.BasicNotions.UpqT.mat g = Formalism.UG.Jpq P Q := by sorry
