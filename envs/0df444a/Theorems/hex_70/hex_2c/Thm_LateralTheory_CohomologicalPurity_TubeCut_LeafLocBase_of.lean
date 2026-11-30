-- Prove2me | Theorems.hex_70.hex_2c.Thm_LateralTheory_CohomologicalPurity_TubeCut_LeafLocBase_of
-- name    : LateralTheory.CohomologicalPurity.TubeCut.LeafLocBase_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:49:16.999129+00:00
-- url     : https://prove2.me/theorems/702c3663-7457-5a17-9923-06bb68e70d31
-- title:
--   Tube Cut: Leaf Loc Base of
-- statement:
--   The Tube Cut construction uses the Leaf Loc Base of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafLocBasePf.lean#L131-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafLocBasePf.lean#L131-L145

import Definitions.hex_0e.hex_bb.Def_Development_EtaleCohomology_CohomologicalPurity_LeafLocCutAug
import Definitions.hex_67.hex_3f.Def_Development_EtaleCohomology_CohomologicalPurity_LeafLocBasePf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut
open LocBasePf

theorem LateralTheory.CohomologicalPurity.TubeCut.LeafLocBase_of : EtaleLocBase := by sorry
