-- Prove2me | Theorems.hex_a5.hex_28.Thm_LateralTheory_CohomologicalPurity_Cl_LeafVanRing_of
-- name    : LateralTheory.CohomologicalPurity.Cl.LeafVanRing_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:35:57.795848+00:00
-- url     : https://prove2.me/theorems/a52866b4-e234-5028-a4c1-a77460b554c8
-- title:
--   Cl: Leaf Van Ring of
-- statement:
--   The Cl construction uses the Leaf Van Ring of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafVanRingPf.lean#L56-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafVanRingPf.lean#L56-L81

import Definitions.hex_a6.hex_fe.Def_Development_EtaleCohomology_CohomologicalPurity_LeafClCut
import Definitions.hex_35.hex_0b.Def_Development_EtaleCohomology_CohomologicalPurity_LeafVanRingPf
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Cl

theorem LateralTheory.CohomologicalPurity.Cl.LeafVanRing_of (hNb : LeafNb) (hTh : LeafThom) : LeafVanRing := by sorry
