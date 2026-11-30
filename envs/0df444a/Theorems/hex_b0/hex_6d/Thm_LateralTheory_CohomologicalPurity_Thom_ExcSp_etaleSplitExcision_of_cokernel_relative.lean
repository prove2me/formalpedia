-- Prove2me | Theorems.hex_b0.hex_6d.Thm_LateralTheory_CohomologicalPurity_Thom_ExcSp_etaleSplitExcision_of_cokernel_relative
-- name    : LateralTheory.CohomologicalPurity.Thom.ExcSp.etaleSplitExcision_of_cokernel_relative
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:01:30.134159+00:00
-- url     : https://prove2.me/theorems/b06d7f7b-e4cf-549f-9f2c-c987a5c0e055
-- title:
--   Exc Sp: etale Split Excision of cokernel relative
-- statement:
--   The Exc Sp construction uses the etale Split Excision of cokernel relative property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafExcSpPfMono.lean#L41-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafExcSpPfMono.lean#L41-L42

import Definitions.hex_45.hex_0c.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcSpPfCone
import Definitions.hex_67.hex_7b.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcSpPfMono
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom LateralTheory.CohomologicalPurity.Thom.ExcSp

theorem LateralTheory.CohomologicalPurity.Thom.ExcSp.etaleSplitExcision_of_cokernel_relative (hK : LeafCokIso) (hR : LeafHsRel) : LateralTheory.CohomologicalPurity.Thom.LeafExcSp := by sorry
