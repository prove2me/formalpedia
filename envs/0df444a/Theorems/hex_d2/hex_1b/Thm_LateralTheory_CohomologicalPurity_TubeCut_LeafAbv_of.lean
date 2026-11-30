-- Prove2me | Theorems.hex_d2.hex_1b.Thm_LateralTheory_CohomologicalPurity_TubeCut_LeafAbv_of
-- name    : LateralTheory.CohomologicalPurity.TubeCut.LeafAbv_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:37:33.510873+00:00
-- url     : https://prove2.me/theorems/d21b13c9-5740-5a3d-946d-57cc3e128891
-- title:
--   Tube Cut: Leaf Abv of
-- statement:
--   The Tube Cut construction uses the Leaf Abv of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafAbvPf.lean#L21-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafAbvPf.lean#L21-L31

import Definitions.hex_a9.hex_41.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTubeCut
import Definitions.hex_ea.hex_18.Def_Development_EtaleCohomology_CohomologicalPurity_LeafAbvPf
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

theorem LateralTheory.CohomologicalPurity.TubeCut.LeafAbv_of : LeafAbv := by sorry
