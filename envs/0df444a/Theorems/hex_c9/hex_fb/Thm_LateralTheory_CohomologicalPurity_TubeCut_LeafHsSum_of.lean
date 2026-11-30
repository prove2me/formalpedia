-- Prove2me | Theorems.hex_c9.hex_fb.Thm_LateralTheory_CohomologicalPurity_TubeCut_LeafHsSum_of
-- name    : LateralTheory.CohomologicalPurity.TubeCut.LeafHsSum_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:37:26.724234+00:00
-- url     : https://prove2.me/theorems/c9fb45e0-ba28-5d53-823c-4c0eac9556b7
-- title:
--   Tube Cut: Leaf Hs Sum of
-- statement:
--   The Tube Cut construction uses the Leaf Hs Sum of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafHsSumPfR.lean#L110-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafHsSumPfR.lean#L110-L110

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

theorem LateralTheory.CohomologicalPurity.TubeCut.LeafHsSum_of (hS : LeafSum) (hP : LeafPbSum) : LeafHsSum := by sorry
