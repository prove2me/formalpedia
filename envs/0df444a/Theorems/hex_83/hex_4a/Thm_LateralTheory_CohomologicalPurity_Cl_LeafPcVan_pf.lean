-- Prove2me | Theorems.hex_83.hex_4a.Thm_LateralTheory_CohomologicalPurity_Cl_LeafPcVan_pf
-- name    : LateralTheory.CohomologicalPurity.Cl.LeafPcVan_pf
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:36:51.141178+00:00
-- url     : https://prove2.me/theorems/834a3c22-0193-583d-9a67-3aa853831ccc
-- title:
--   Cl: Leaf Pc Van pf
-- statement:
--   The Cl construction uses the Leaf Pc Van pf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafDescPf.lean#L89-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafDescPf.lean#L89-L94

import Definitions.hex_a6.hex_fe.Def_Development_EtaleCohomology_CohomologicalPurity_LeafClCut
import Definitions.hex_93.hex_88.Def_Development_EtaleCohomology_CohomologicalPurity_LeafDescPf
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Cl

theorem LateralTheory.CohomologicalPurity.Cl.LeafPcVan_pf : LeafPcVan := by sorry
