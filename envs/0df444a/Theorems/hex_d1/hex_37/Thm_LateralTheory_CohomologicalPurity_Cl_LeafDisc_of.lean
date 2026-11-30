-- Prove2me | Theorems.hex_d1.hex_37.Thm_LateralTheory_CohomologicalPurity_Cl_LeafDisc_of
-- name    : LateralTheory.CohomologicalPurity.Cl.LeafDisc_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:52:32.653603+00:00
-- url     : https://prove2.me/theorems/d1379abd-1310-502d-82c4-a6eb9243e340
-- title:
--   Cl: Leaf Disc of
-- statement:
--   The Cl construction uses the Leaf Disc of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafDiscPf.lean#L120-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafDiscPf.lean#L120-L145

import Definitions.hex_a6.hex_fe.Def_Development_EtaleCohomology_CohomologicalPurity_LeafClCut
import Definitions.hex_0a.hex_48.Def_Development_EtaleCohomology_KummerTheory_DictNormalPf
import Definitions.hex_f1.hex_7a.Def_Development_EtaleCohomology_CohomologicalPurity_LeafDiscPf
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
open DiscPf

theorem LateralTheory.CohomologicalPurity.Cl.LeafDisc_of (hN : LeafDiscNrm) : LeafDisc := by sorry
