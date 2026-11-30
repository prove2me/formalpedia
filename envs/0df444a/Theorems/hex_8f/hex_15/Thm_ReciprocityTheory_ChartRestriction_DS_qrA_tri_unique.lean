-- Prove2me | Theorems.hex_8f.hex_15.Thm_ReciprocityTheory_ChartRestriction_DS_qrA_tri_unique
-- name    : ReciprocityTheory.ChartRestriction.DS.qrA_tri_unique
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:03:04.545138+00:00
-- url     : https://prove2.me/theorems/8f15ca73-af07-5a4f-8a18-377cfd3d9cc3
-- title:
--   DS: qr A tri unique
-- statement:
--   The DS construction uses the qr A tri unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/QrMapMeasurableSetImage.lean#L81-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/QrMapMeasurableSetImage.lean#L81-L137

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

theorem ReciprocityTheory.ChartRestriction.DS.qrA_tri_unique {U R R' : Matrix (Fin N) (Fin N) ℂ} {t t' : TriCo N} (ht : t ∈ triPos N)
    (ht' : t' ∈ triPos N) (hR : R = upMat t) (hR' : R' = upMat t')
    (h1 : U * R = R') (h2 : Uᴴ * R' = R) : t = t' := by sorry
