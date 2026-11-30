-- Prove2me | Theorems.hex_d6.hex_77.Thm_ReciprocityTheory_ChartRestriction_DS_qrA_upMat_tri
-- name    : ReciprocityTheory.ChartRestriction.DS.qrA_upMat_tri
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T16:13:16.873899+00:00
-- url     : https://prove2.me/theorems/d677eefe-ba6a-5bd6-9e0f-effd8f316565
-- title:
--   DS: qr A up Mat tri
-- statement:
--   The DS construction uses the qr A up Mat tri property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/QrMapMeasurableSetImage.lean#L37-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/QrMapMeasurableSetImage.lean#L37-L41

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

theorem ReciprocityTheory.ChartRestriction.DS.qrA_upMat_tri (t : TriCo N) : (upMat t).IsUpperTriangular := by sorry
