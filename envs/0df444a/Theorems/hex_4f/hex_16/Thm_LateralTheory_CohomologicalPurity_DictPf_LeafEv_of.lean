-- Prove2me | Theorems.hex_4f.hex_16.Thm_LateralTheory_CohomologicalPurity_DictPf_LeafEv_of
-- name    : LateralTheory.CohomologicalPurity.DictPf.LeafEv_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:49:53.272145+00:00
-- url     : https://prove2.me/theorems/4f1668e5-af75-506b-b7a6-722b8e04d9aa
-- title:
--   Dict Pf: Leaf Ev of
-- statement:
--   The Dict Pf construction uses the Leaf Ev of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafEvPf.lean#L38-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafEvPf.lean#L38-L50

import Definitions.hex_30.hex_de.Def_Development_EtaleCohomology_CohomologicalPurity_LeafDictPf
import Definitions.hex_fb.hex_52.Def_Development_EtaleCohomology_CohomologicalPurity_LeafEvPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.KummerTheory.FlasquePf
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.DictPf

theorem LateralTheory.CohomologicalPurity.DictPf.LeafEv_of : LeafEv := by sorry
