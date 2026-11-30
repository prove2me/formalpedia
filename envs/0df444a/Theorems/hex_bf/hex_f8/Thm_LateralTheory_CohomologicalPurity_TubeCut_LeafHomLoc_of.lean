-- Prove2me | Theorems.hex_bf.hex_f8.Thm_LateralTheory_CohomologicalPurity_TubeCut_LeafHomLoc_of
-- name    : LateralTheory.CohomologicalPurity.TubeCut.LeafHomLoc_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:54:53.732331+00:00
-- url     : https://prove2.me/theorems/bff8faee-e324-5762-9ea9-a92e43dcca8a
-- title:
--   Tube Cut: Leaf Hom Loc of
-- statement:
--   The Tube Cut construction uses the Leaf Hom Loc of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafHomLocPf.lean#L80-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafHomLocPf.lean#L80-L104

import Definitions.hex_83.hex_b6.Def_Development_EtaleCohomology_CohomologicalPurity_LeafAugLocalPf
import Definitions.hex_f6.hex_d5.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHomLocPf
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
open HomLocPf

theorem LateralTheory.CohomologicalPurity.TubeCut.LeafHomLoc_of : LeafHomLoc := by sorry
