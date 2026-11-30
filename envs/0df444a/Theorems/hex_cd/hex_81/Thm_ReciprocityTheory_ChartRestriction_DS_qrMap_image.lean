-- Prove2me | Theorems.hex_cd.hex_81.Thm_ReciprocityTheory_ChartRestriction_DS_qrMap_image
-- name    : ReciprocityTheory.ChartRestriction.DS.qrMap_image
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T16:13:18.782632+00:00
-- url     : https://prove2.me/theorems/cd818eb3-0ddf-59bc-81b9-cf29c75209cd
-- title:
--   DS: qr Map image
-- statement:
--   The DS construction uses the qr Map image property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/QrMapMeasurableSetImage.lean#L267-L287
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/QrMapMeasurableSetImage.lean#L267-L287

import Definitions.hex_fa.hex_b3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_TriDens
import Definitions.hex_d9.hex_91.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_QrMapMeasurableSetImage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {N : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.qrMap_image :
    qrMap '' (Set.univ ×ˢ triPos N) = {Z : Fin N → Fin N → ℂ | (Matrix.of Z).det ≠ 0} := by sorry
