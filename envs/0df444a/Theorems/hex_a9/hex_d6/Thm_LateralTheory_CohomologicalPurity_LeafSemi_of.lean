-- Prove2me | Theorems.hex_a9.hex_d6.Thm_LateralTheory_CohomologicalPurity_LeafSemi_of
-- name    : LateralTheory.CohomologicalPurity.LeafSemi_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:29:26.339813+00:00
-- url     : https://prove2.me/theorems/a9d6c4bc-785e-5104-87b5-30ed24c8117e
-- title:
--   Cohomological Purity: Leaf Semi of
-- statement:
--   The Cohomological Purity construction uses the Leaf Semi of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafSemiPf.lean#L8-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafSemiPf.lean#L8-L41

import Definitions.hex_fb.hex_aa.Def_Development_EtaleCohomology_CohomologicalPurity_LeafIndExc
import Definitions.hex_7e.hex_13.Def_Development_EtaleCohomology_CohomologicalPurity_LeafSemiPf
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
open LateralTheory LateralTheory.CohomologicalPurity

theorem LateralTheory.CohomologicalPurity.LeafSemi_of : LeafSemi := by sorry
