-- Prove2me | Theorems.hex_7b.hex_26.Thm_LateralTheory_CohomologicalPurity_Thom_LeafTailNerve_of
-- name    : LateralTheory.CohomologicalPurity.Thom.LeafTailNerve_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:54:51.975158+00:00
-- url     : https://prove2.me/theorems/7b267792-6d25-4897-a206-50177faca3c8
-- title:
--   Thom: Leaf Tail Nerve of
-- statement:
--   The Thom construction uses the Leaf Tail Nerve of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafTailNervePf.lean#L37-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafTailNervePf.lean#L37-L60

import Definitions.hex_bb.hex_62.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTailRepPf
import Definitions.hex_4c.hex_bb.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTailNervePf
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

theorem LateralTheory.CohomologicalPurity.Thom.LeafTailNerve_of (hN : LeafNerveSplit) (hU : LeafUnitsRep) : LeafTailNerve := by sorry
