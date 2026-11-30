-- Prove2me | Theorems.hex_90.hex_00.Thm_LateralTheory_CohomologicalPurity_TubeCut_LeafZ_of
-- name    : LateralTheory.CohomologicalPurity.TubeCut.LeafZ_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T21:29:36.694366+00:00
-- url     : https://prove2.me/theorems/9000d890-ad7d-5711-bc9f-a6d81fe0fa8a
-- title:
--   Tube Cut: Leaf Z of
-- statement:
--   The Tube Cut construction uses the Leaf Z of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafZPf.lean#L51-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafZPf.lean#L51-L74

import Definitions.hex_a9.hex_41.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTubeCut
import Definitions.hex_03.hex_93.Def_Development_EtaleCohomology_CohomologicalPurity_LeafZPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut

theorem LateralTheory.CohomologicalPurity.TubeCut.LeafZ_of : LeafZ := by sorry
