-- Prove2me | Theorems.hex_a5.hex_63.Thm_ReciprocityTheory_ChartRestriction_DS_PolarCoordinateComparison_mat_iso_symm
-- name    : ReciprocityTheory.ChartRestriction.DS.PolarCoordinateComparison.mat_iso_symm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T14:53:55.807408+00:00
-- url     : https://prove2.me/theorems/a563b643-960b-5d88-8fce-faa04cd436c4
-- title:
--   Polar Coordinate Comparison: mat iso symm
-- statement:
--   The Polar Coordinate Comparison construction uses the mat iso symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/BridgeA.lean#L78-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/BridgeA.lean#L78-L79

import Definitions.hex_9f.hex_07.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_VolUDensity
import Definitions.hex_11.hex_32.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_IntegralGaussEOmPhiOmE
import Definitions.hex_a6.hex_98.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_BridgeA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory Filter Topology
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
open ReciprocityTheory.ChartRestriction.DS.PolarCoordinateComparison
variable {N : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.PolarCoordinateComparison.mat_iso_symm (N : ℕ) (k : UNgrp N) :
    Formalism.BasicNotions.UpqT.mat ((iso N).symm k) = reindex (eN N).symm (eN N).symm (toM k) := by sorry
