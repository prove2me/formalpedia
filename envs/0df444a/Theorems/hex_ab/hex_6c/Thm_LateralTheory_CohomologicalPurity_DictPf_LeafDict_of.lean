-- Prove2me | Theorems.hex_ab.hex_6c.Thm_LateralTheory_CohomologicalPurity_DictPf_LeafDict_of
-- name    : LateralTheory.CohomologicalPurity.DictPf.LeafDict_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:44:21.199293+00:00
-- url     : https://prove2.me/theorems/ab6cb76f-d1a4-5acb-8977-3a42b7fec8ee
-- title:
--   Dict Pf: Leaf Dict of
-- statement:
--   The Dict Pf construction uses the Leaf Dict of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafDictPf.lean#L270-L272
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafDictPf.lean#L270-L272

import Definitions.hex_a6.hex_fe.Def_Development_EtaleCohomology_CohomologicalPurity_LeafClCut
import Definitions.hex_ac.hex_10.Def_Development_EtaleCohomology_KummerTheory_FlasquePf
import Definitions.hex_30.hex_de.Def_Development_EtaleCohomology_CohomologicalPurity_LeafDictPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.DictPf

theorem LateralTheory.CohomologicalPurity.DictPf.LeafDict_of (hD : Cl.LeafDisc) (hE : LeafEv) (hP : LeafPair) (hB : LeafDbl) : Cl.LeafDict := by sorry
