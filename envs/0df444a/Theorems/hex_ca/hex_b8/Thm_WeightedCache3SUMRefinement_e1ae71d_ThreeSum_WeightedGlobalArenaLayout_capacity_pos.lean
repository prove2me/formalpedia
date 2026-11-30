-- Prove2me | Theorems.hex_ca.hex_b8.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalArenaLayout_capacity_pos
-- name    : WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedGlobalArenaLayout.capacity_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T11:23:45.057926+00:00
-- url     : https://prove2.me/theorems/cab8f203-0093-4878-84af-0208a6669502
-- title:
--   capacity_pos
-- statement:
--   Refined weighted-cache 3SUM lemma. Its formal statement preserves the complete source hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/e1ae71db2231f172c6541820e2ce0a54aa14fc64/Submission/Weighted/Global/TernaryArenaLayout.lean#L89-L92
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/e1ae71db2231f172c6541820e2ce0a54aa14fc64/Submission/Weighted/Global/TernaryArenaLayout.lean#L89-L92

import Definitions.hex_30.hex_b8.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_GlobalBank
import Definitions.hex_38.hex_0f.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_SourceCountHost
import Definitions.hex_4c.hex_39.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernaryArenaLayout
import Theorems.hex_e0.hex_80.Thm_ThreeSum_KaratsubaInterface_capacity_pos

set_option autoImplicit false
open WeightedCache3SUMRefinement_e1ae71d
open _root_.ThreeSum
open WeightedCache3SUMRefinement_e1ae71d.ThreeSum WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedGlobalArenaLayout

theorem WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedGlobalArenaLayout.capacity_pos (D E U : ℕ) : 256≤capacity D E U := by sorry
