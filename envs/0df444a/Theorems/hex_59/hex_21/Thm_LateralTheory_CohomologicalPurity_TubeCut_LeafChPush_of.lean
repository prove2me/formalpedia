-- Prove2me | Theorems.hex_59.hex_21.Thm_LateralTheory_CohomologicalPurity_TubeCut_LeafChPush_of
-- name    : LateralTheory.CohomologicalPurity.TubeCut.LeafChPush_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:44:55.146197+00:00
-- url     : https://prove2.me/theorems/5921eb8d-ed36-5f0a-aae8-458a7717cae1
-- title:
--   Tube Cut: Leaf Ch Push of
-- statement:
--   The Tube Cut construction uses the Leaf Ch Push of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafChPushPf.lean#L53-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafChPushPf.lean#L53-L56

import Definitions.hex_8a.hex_6c.Def_Development_EtaleCohomology_CohomologicalPurity_LeafRelPf
import Definitions.hex_36.hex_b2.Def_Development_EtaleCohomology_CohomologicalPurity_LeafChPushPf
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

theorem LateralTheory.CohomologicalPurity.TubeCut.LeafChPush_of : LeafChPush := by sorry
