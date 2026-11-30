-- Prove2me | Theorems.hex_ac.hex_60.Thm_LateralTheory_CohomologicalPurity_TubeCut_LeafSum_of
-- name    : LateralTheory.CohomologicalPurity.TubeCut.LeafSum_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:37:44.970131+00:00
-- url     : https://prove2.me/theorems/ac60dd33-9aa7-547e-bdb0-336fc6c57353
-- title:
--   Tube Cut: Leaf Sum of
-- statement:
--   The Tube Cut construction uses the Leaf Sum of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafSumPf.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafSumPf.lean#L19-L21

import Definitions.hex_a9.hex_41.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTubeCut
import Definitions.hex_1e.hex_24.Def_Development_EtaleCohomology_CohomologicalPurity_LeafSumPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut
open SumCut

theorem LateralTheory.CohomologicalPurity.TubeCut.LeafSum_of (hc : LeafChainsSum) (hk : LeafHKSum) : LeafSum := by sorry
