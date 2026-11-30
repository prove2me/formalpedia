-- Prove2me | Theorems.hex_c2.hex_32.Thm_LateralTheory_CohomologicalPurity_Thom_ExcSp_leafConeCok
-- name    : LateralTheory.CohomologicalPurity.Thom.ExcSp.leafConeCok
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:58:13.00826+00:00
-- url     : https://prove2.me/theorems/c232e7e3-5853-58ac-a788-ebb26e3c3f0c
-- title:
--   Exc Sp: leaf Cone Cok
-- statement:
--   The Exc Sp construction uses the leaf Cone Cok property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafExcSpPfCone.lean#L9-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafExcSpPfCone.lean#L9-L42

import Definitions.hex_7f.hex_b2.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcSpPf
import Definitions.hex_45.hex_0c.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcSpPfCone
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom LateralTheory.CohomologicalPurity.Thom.ExcSp
open GlobalTheory.EtC

theorem LateralTheory.CohomologicalPurity.Thom.ExcSp.leafConeCok : LeafConeCok := by sorry
