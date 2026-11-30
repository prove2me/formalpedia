-- Prove2me | Theorems.hex_af.hex_d2.Thm_LateralTheory_CohomologicalPurity_Thom_Pj_tail_line
-- name    : LateralTheory.CohomologicalPurity.Thom.Pj.tail_line
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:27:55.781492+00:00
-- url     : https://prove2.me/theorems/afd2a924-c0d9-5d3b-adb5-2bfe824557c7
-- title:
--   Pj: tail line
-- statement:
--   The Pj construction uses the tail line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafThomCutDef.lean#L77-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafThomCutDef.lean#L77-L77

import Definitions.hex_fb.hex_aa.Def_Development_EtaleCohomology_CohomologicalPurity_LeafIndExc
import Definitions.hex_97.hex_af.Def_Development_EtaleCohomology_CohomologicalPurity_LeafThomCutDef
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom

theorem LateralTheory.CohomologicalPurity.Thom.Pj.tail_line (d : ℕ) : Pj.tail d ≫ Pj.line d 0 = Pj.line (d + 1) 1 := by sorry
