-- Prove2me | Theorems.hex_c1.hex_b0.Thm_LateralTheory_CohomologicalPurity_TubeCut_leafDiscSumH
-- name    : LateralTheory.CohomologicalPurity.TubeCut.leafDiscSumH
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:37:26.851883+00:00
-- url     : https://prove2.me/theorems/c1b09b88-e4e9-537e-a442-2e1cda21fb67
-- title:
--   Tube Cut: leaf Disc Sum H
-- statement:
--   The Tube Cut construction uses the leaf Disc Sum H property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafHsSumPfR.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafHsSumPfR.lean#L17-L19

import Definitions.hex_a9.hex_41.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTubeCut
import Definitions.hex_46.hex_fc.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHsSumPfR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut

theorem LateralTheory.CohomologicalPurity.TubeCut.leafDiscSumH : LeafDiscSumH := by sorry
