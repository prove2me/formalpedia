-- Prove2me | Theorems.hex_b5.hex_fa.Thm_ReciprocityTheory_ChartRestriction_DS_isClosedEmbedding_umatA
-- name    : ReciprocityTheory.ChartRestriction.DS.isClosedEmbedding_umatA
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:26:49.089055+00:00
-- url     : https://prove2.me/theorems/b5fa19df-f88b-556a-aa0b-8af7f649ff62
-- title:
--   DS: is Closed Embedding umat A
-- statement:
--   The DS construction uses the is Closed Embedding umat A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/NormSubOneLeOfHsdA.lean#L40-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/NormSubOneLeOfHsdA.lean#L40-L91

import Definitions.hex_08.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_MeasurePreservingMulRight
import Definitions.hex_7a.hex_c2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_NormSubOneLeOfHsdA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory Topology
open scoped ContDiff
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.isClosedEmbedding_umatA (ε : Fin n → Bool) :
    IsClosedEmbedding (fun g : Formalism.REAL.UJ ε => Formalism.MainNotions.S.umat g) := by sorry
