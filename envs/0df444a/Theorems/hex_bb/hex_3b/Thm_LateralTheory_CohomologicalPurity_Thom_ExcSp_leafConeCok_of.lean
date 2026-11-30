-- Prove2me | Theorems.hex_bb.hex_3b.Thm_LateralTheory_CohomologicalPurity_Thom_ExcSp_leafConeCok_of
-- name    : LateralTheory.CohomologicalPurity.Thom.ExcSp.leafConeCok_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T21:31:54.134332+00:00
-- url     : https://prove2.me/theorems/bb3b8ed9-6524-5c58-9e00-aa2cffda21ea
-- title:
--   Exc Sp: leaf Cone Cok of
-- statement:
--   The Exc Sp construction uses the leaf Cone Cok of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafConeCokPf.lean#L32-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafConeCokPf.lean#L32-L46

import Definitions.hex_1c.hex_9f.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHsRelPfSplit
import Definitions.hex_9f.hex_00.Def_Development_EtaleCohomology_CohomologicalPurity_LeafConeCokPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits GlobalTheory.EtC CochainComplex
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom LateralTheory.CohomologicalPurity.Thom.ExcSp

theorem LateralTheory.CohomologicalPurity.Thom.ExcSp.leafConeCok_of : LeafConeCok := by sorry
