-- Prove2me | Theorems.hex_a1.hex_d3.Thm_ThreeSum_ReportingHostCatalogSelection_selected_box_end
-- name    : ThreeSum.ReportingHostCatalogSelection.selected_box_end
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T12:19:42.089628+00:00
-- url     : https://prove2.me/theorems/a1d32af6-4c0a-418c-a020-3d95e0aea9d0
-- title:
--   Reporting Host Catalog Selection: selected box end
-- statement:
--   The Reporting Host Catalog Selection construction uses the selected box end property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/ReportingHostCatalogSelection.lean#L63-L70
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/ReportingHostCatalogSelection.lean#L63-L70

import Definitions.hex_51.hex_06.Def_Submission_ThreeSum_LightReportingCatalogIndex
import Definitions.hex_66.hex_7c.Def_Submission_ThreeSum_LightReportingSuffixQueryIndexed
import Definitions.hex_23.hex_c0.Def_Submission_ThreeSum_ReportingHostCatalogSelection
set_option autoImplicit false
open ThreeSum ThreeSum.ReportingHostCatalogSelection
open Light ThreeSum.SubsetAddress ThreeSum.LightPascal
open BlockRows BlockForced BlockEncoding BlockIndexedQuery StoredReporting
open GlobalEncoding LocalCoverBounds RawIncidences RawReporting RawPrefixCounts LightBlockQuery
open ReportingHostSuffix ReportingHostPrefixCatalog ReportingHostPrefixOrder
open LightReportingPrefixCatalog LightReportingSuffixCatalog
variable {β γ : Type*} [Fintype β] [Fintype γ] [DecidableEq β] [DecidableEq γ]

theorem ThreeSum.ReportingHostCatalogSelection.selected_box_end {N i boxBase boxCut V upper : ℕ} (hi : i < N)
    (hboxes : boxBase+N*stride V boxCut ≤ upper) :
    boxBase+i*stride V boxCut+(V+1)*downsetCap V boxCut ≤ upper := by sorry
