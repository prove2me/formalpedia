-- Prove2me | Theorems.hex_d6.hex_1a.Thm_LateralTheory_CohomologicalPurity_Cl_Flq_LeafFlq_of
-- name    : LateralTheory.CohomologicalPurity.Cl.Flq.LeafFlq_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:33:59.330025+00:00
-- url     : https://prove2.me/theorems/d61aefed-2cda-59ca-a9c4-3a7b27eff473
-- title:
--   Flq: Leaf Flq of
-- statement:
--   The Flq construction uses the Leaf Flq of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafFlqPf.lean#L53-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafFlqPf.lean#L53-L113

import Definitions.hex_a6.hex_fe.Def_Development_EtaleCohomology_CohomologicalPurity_LeafClCut
import Definitions.hex_76.hex_c9.Def_Development_EtaleCohomology_CohomologicalPurity_LeafFlqPf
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Cl LateralTheory.CohomologicalPurity.Cl.Flq

theorem LateralTheory.CohomologicalPurity.Cl.Flq.LeafFlq_of (hZ : LateralTheory.CohomologicalPurity.Cl.LeafZorn) (hA : LeafBdAdd) (hBZ : LeafBZ) (hL : LeafZloc) (h0 : LeafZero)
    (hS : LeafStep) (hT : LeafTop) : LateralTheory.CohomologicalPurity.Cl.LeafFlq := by sorry
